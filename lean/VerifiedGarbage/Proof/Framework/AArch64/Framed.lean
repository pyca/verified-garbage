module

public import VerifiedGarbage.Impl.Frame.AArch64
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubAll
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
public import VerifiedGarbage.Proof.Framework.AArch64.ResidueScrub
public import VerifiedGarbage.Proof.Framework.AArch64.Unreached
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Proof.Framework.ConstMem

/-!
# A function with a frame record (AArch64)

`framed_scrubbed`: code verified for a function, with `stack` bytes
of stack, is verified as `framed` runs it, with 16 more, if the function's
arguments are all in registers and its postcondition reads the memory on
return only within its buffers.

The code's run is its run from the state it is verified in, the caller's with
the stack pointer moved down by 16 and `x29` set to it (`inner`): that state's
memory does not have the frame record, but the code cannot tell, since the
record is in no region the code may access, and above every frame of its own
(`Above`). So neither the precondition, nor what the function leaks, nor its
public data need to be shown not to depend on the record's bytes. The same
facts give that the code leaves the record as it was, so that the pop loads
the caller's `x29` and `x30`.
-/

@[expose] public section

namespace VG.AArch64

open VG.Impl.Frame.AArch64 VG.AArch64.Scrub

/-! ## Memory above the code's frames -/

/-- No byte of `X` is in a region `s` permits, and all are at or above its
stack pointer, below which its frames are. -/
structure Above (X : Addr → Prop) (s : State) : Prop where
  regions : ∀ r ∈ s.rd ++ s.wr, ∀ x, r.Contains x 1 → ¬ X x
  sp : ∀ x, X x → s.sp.toNat ≤ x.toNat

section
variable {X : Addr → Prop}

theorem Above.unreached {s : State} (h : Above X s) : Unreached X 0 s where
  regions := h.regions
  room := Nat.zero_le _
  stack x hx := by simp only [Region.Contains] at hx; omega_using [hx]

theorem Above.congr {s s' : State} (h : Above X s) (hr : s'.rd = s.rd) (hw : s'.wr = s.wr)
    (hs : s'.sp = s.sp) : Above X s' :=
  ⟨by rw [hr, hw]; exact h.regions, by rw [hs]; exact h.sp⟩

/-- The `n` bytes below the stack pointer are below every byte of `X`. -/
theorem Above.below {s : State} (h : Above X s) {n : Nat} (hn : n ≤ s.sp.toNat) :
    ∀ x, (Region.mk (s.sp - BitVec.ofNat 64 n) n).Contains x 1 → ¬ X x := fun x hx hX => by
  have h₁ := h.sp x hX
  have h₂ := toNat_sub_ofNat' hn
  have h₃ := s.sp.isLt
  simp only [Region.Contains] at hx
  bv_omega

/-- A frame of `n` bytes, whose region is within them, keeps `X` above. -/
theorem Above.frame {s s₁ : State} (h : Above X s) {n : Nat} (hn : n ≤ s.sp.toNat)
    (hsp : s₁.sp = s.sp - BitVec.ofNat 64 n) (hr : s₁.rd = s.rd) {f : Region} (hw : s₁.wr = f :: s.wr)
    (hf : Region.Sub f ⟨s.sp - BitVec.ofNat 64 n, n⟩) : Above X s₁ where
  regions r hr' x hx := by
    rw [hr, hw] at hr'
    simp only [List.mem_append, List.mem_cons] at hr'
    rcases hr' with hr' | rfl | hr'
    · exact h.regions r (List.mem_append_left _ hr') x hx
    · exact h.below hn x (hf x hx)
    · exact h.regions r (List.mem_append_right _ hr') x hx
  sp x hx := by
    rw [hsp, toNat_sub_ofNat' hn]
    exact Nat.le_trans (Nat.sub_le _ _) (h.sp x hx)

/-- Opening a frame, with other bytes in `X`: the push takes `n` bytes below
the stack pointer, and writes only there. -/
theorem push_above {s s₁ : State} {i : Instr} (hA : Above X s) {m : Mem} (hm : AgreeOff X s.mem m)
    (h : push i s = some s₁) :
    ∃ m₁, push i (s.withMem m) = some (s₁.withMem m₁) ∧ AgreeOff X s₁.mem m₁ ∧ Above X s₁ ∧
      (∀ x, X x → s₁.mem x = s.mem x) ∧ ∀ x, (popReads s₁).Contains x 1 → ¬ X x := by
  have hw16 : ∀ {n : Nat} (_ : 16 ≤ n) (_ : n ≤ s.sp.toNat) (x : Addr),
      (Region.mk (s.sp - BitVec.ofNat 64 n) 16).Contains x 1 → ¬ X x := fun h16 hn x hx =>
    hA.below hn x (Nat.le_trans hx h16)
  have hwr : ∀ {n k : Nat} (_ : k + 8 ≤ n) (_ : n ≤ s.sp.toNat) (m' : Mem) (v : BitVec (8 * 8)) (x : Addr),
      X x → (m'.write (s.sp - BitVec.ofNat 64 n + BitVec.ofNat 64 k) 8 v) x = m' x := fun {n k} hk hn m' v x hx => by
    simp only [Mem.write]
    refine ite_eq_right_iff.mpr fun hlt => absurd hx (hA.below hn x ?_)
    have := s.sp.isLt
    simp only [Region.Contains]
    bv_omega
  cases i with
  | alloc bytes =>
    simp only [push] at h ⊢
    split at h <;> [rename_i hc; cases h]
    cases h
    exact ⟨m, by simp only [State.withMem_sp, hc, and_self, ite_true]; rfl, hm,
      hA.frame hc.2.2.2 rfl rfl rfl (fun _ hx => hx), fun _ _ => rfl, by
        rw [popReads_of_ne rfl fun e => absurd (congrArg Region.len e) (Nat.ne_of_gt hc.1)]
        exact hw16 (by omega_using [hc]) hc.2.2.2⟩
  | pushPair t1 t2 bytes =>
    simp only [push] at h ⊢
    split at h <;> [rename_i hc; cases h]
    cases h
    refine ⟨(m.write (s.sp - BitVec.ofNat 64 bytes) 8 (s.gpr t1)).write
        (s.sp - BitVec.ofNat 64 bytes + 8) 8 (s.gpr t2),
      by simp only [State.withMem_sp, hc, and_self, ite_true]; rfl,
      (hm.write _ _ _).write _ _ _, hA.frame hc.2.2.2 rfl rfl rfl (pairRegion_sub hc.1 (by omega_using [hc.2.1])),
      fun x hx => ?_, by
        rw [popReads_of_ne rfl (pairRegion_ne hc.1 (by omega_using [hc.2.1]))]
        exact hw16 hc.1 hc.2.2.2⟩
    refine (hwr (k := 8) (by omega_using [hc]) hc.2.2.2 _ _ x hx).trans ?_
    have := hwr (k := 0) (by omega_using [hc]) hc.2.2.2 s.mem (s.gpr t1) x hx
    rwa [BitVec.add_zero] at this
  | push r =>
    simp only [push] at h ⊢
    split at h <;> [rename_i hc; cases h]
    cases h
    refine ⟨m.write (s.sp - 16) 8 (s.gpr r), by simp only [State.withMem_sp, hc, ite_true]; rfl,
      hm.write _ _ _, hA.frame hc rfl rfl rfl (fun _ hx => hx), fun x hx => ?_, by
        rw [popReads_of_ne rfl fun e => by cases congrArg Region.len e]
        exact hw16 (n := 16) (by decide) hc⟩
    have := hwr (n := 16) (k := 0) (by decide) hc s.mem (s.gpr r) x hx
    rwa [BitVec.add_zero] at this
  | allocDyn r tmp max =>
    simp only [push] at h ⊢
    split at h <;> [rename_i hc; cases h]
    cases h
    refine ⟨m.write (s.sp - BitVec.ofNat 64 ((s.gpr r).toNat + 16)) 8 s.sp, (ite_eq_left hc).trans rfl,
      hm.write _ _ _, hA.frame hc.2.2.2.1 rfl rfl rfl (fun x hx => ?_), fun x hx => ?_,
      by
        rw [popReads_of_ne rfl fun e => absurd (congrArg Region.len e) (Nat.ne_of_gt hc.1)]
        exact hw16 (by omega) hc.2.2.2.1⟩
    · have := hc.2.2.2.1
      have := s.sp.isLt
      simp only [Region.Contains] at hx ⊢; bv_omega
    · have := hwr (k := 0) (by omega) hc.2.2.2.1 s.mem s.sp x hx
      rwa [BitVec.add_zero] at this
  | strLrPre bytes =>
    simp only [push] at h ⊢
    split at h <;> [rename_i hc; cases h]
    cases h
    refine ⟨m.write (s.sp - BitVec.ofNat 64 bytes) 8 (s.gpr .x30),
      by simp only [State.withMem_sp, hc, and_self, ite_true]; rfl,
      hm.write _ _ _, hA.frame hc.2.2.2 rfl rfl rfl (fun x hx => ?_), fun x hx => ?_, by
        rw [popReads_of_ne rfl fun e => by have := congrArg Region.base e; bv_omega]
        exact hw16 hc.1 hc.2.2.2⟩
    · have := hc.1
      have := hc.2.1
      simp only [Region.Contains] at hx ⊢
      bv_omega
    · have := hwr (k := 0) (by omega_using [hc]) hc.2.2.2 s.mem (s.gpr .x30) x hx
      rwa [BitVec.add_zero] at this
  | sturFp =>
    simp only [push] at h ⊢
    split at h <;> [rename_i hc; cases h]
    cases h
    refine ⟨m.write (s.sp - 8) 8 (s.gpr .x29), by simp only [State.withMem_sp, hc, ite_true]; rfl,
      hm.write _ _ _, hA.frame (n := 0) (Nat.zero_le _) (BitVec.sub_zero _).symm rfl rfl (fun x hx => ?_),
      fun x hx => ?_, by rw [popReads_fp rfl]; exact hA.below (n := 8) hc⟩
    · simp only [Region.Contains] at hx; omega_using [hx]
    · have := hwr (n := 8) (k := 0) (by decide) hc s.mem (s.gpr .x29) x hx
      rwa [BitVec.add_zero] at this
  | _ => simp only [push, reduceCtorEq] at h

/-- Closing a frame below `X` leaves `X`. -/
theorem pop_above {i j : Instr} {s s₁ s₂ s' : State} (hA : Above X s) (hp : push i s = some s₁)
    (hq : pop j s₁ s₂ = some s') : ∀ x, X x → s'.mem x = s₂.mem x := by
  obtain ⟨r, hr, f⟩ := pop_mem hq
  obtain ⟨n, hn, hk⟩ : ∃ n, n ≤ s.sp.toNat ∧ ∀ q : Region,
      (q = ⟨s₁.sp, (r.base - s₁.sp).toNat + r.len⟩ ∨ r = ⟨s₁.sp, 0⟩ ∧ q = ⟨s₁.sp - 8, 8⟩) →
        Region.Sub q ⟨s.sp - BitVec.ofNat 64 n, n⟩ := by
    cases i <;> simp only [push, reduceCtorEq] at hp <;> split at hp <;> cases hp <;>
      simp only [List.head?_cons, Option.some.injEq] at hr <;> subst hr <;> rename_i hc
    · refine ⟨16, hc, fun q hq x hx => ?_⟩
      rcases hq with rfl | ⟨e, -⟩ <;> [skip; cases congrArg Region.len e]
      simp only [Region.Contains] at hx ⊢; bv_omega
    · refine ⟨_, hc.2.2.2, fun q hq x hx => ?_⟩
      rcases hq with rfl | ⟨e, -⟩ <;> [skip; exact absurd e (pairRegion_ne hc.1 (by omega_using [hc.2.1]))]
      obtain ⟨k, n, hk, hr, -⟩ := pairRegion_eq _ (s.sp - BitVec.ofNat 64 _) hc.1
      have := hc.2.2.2
      rw [hr] at hx
      simp only [Region.Contains] at hx ⊢; bv_omega
    · refine ⟨_, hc.2.2.2, fun q hq x hx => ?_⟩
      have := hc.1
      have := hc.2.1
      rcases hq with rfl | ⟨e, -⟩ <;> [skip; (have := congrArg Region.base e; bv_omega)]
      simp only [Region.Contains] at hx ⊢; bv_omega
    · refine ⟨8, hc, fun q hq x hx => ?_⟩
      rcases hq with rfl | ⟨-, rfl⟩ <;> [skip; exact hx]
      simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero] at hx; omega_using [hx]
    · refine ⟨_, hc.2.2.2, fun q hq x hx => ?_⟩
      have := hc.2.2.2
      rcases hq with rfl | ⟨e, -⟩ <;> [skip; exact absurd (congrArg Region.len e) (Nat.ne_of_gt hc.1)]
      simp only [Region.Contains] at hx ⊢; bv_omega
    · refine ⟨_, hc.2.2.2.1, fun q hq x hx => ?_⟩
      have := hc.2.2.2.1
      rcases hq with rfl | ⟨e, -⟩ <;> [skip; exact absurd (congrArg Region.len e) (Nat.ne_of_gt hc.1)]
      simp only [Region.Contains] at hx ⊢; bv_omega
  intro x hx
  rcases f with f | ⟨e, f⟩
  · refine f x fun r' hr' => ?_
    simp only [List.mem_singleton] at hr'; subst hr'
    exact fun hc => hA.below hn x (hk _ (.inl rfl) x hc) hx
  · refine f x fun r' hr' => ?_
    simp only [List.mem_singleton] at hr'; subst hr'
    exact fun hc => hA.below hn x (hk _ (.inr ⟨e, rfl⟩) x hc) hx

/-- Code run with other bytes in `X`, which no region holds and which are
above the stack pointer, runs the same, and changes no byte of `X`. -/
theorem Exec.above {c : Prog isa} {s s' : State} {t : List Leak} (h : Exec isa c s t s') :
    Above X s → ∀ {m : Mem}, AgreeOff X s.mem m →
      ∃ m', Exec isa c (s.withMem m) t (s'.withMem m') ∧ AgreeOff X s'.mem m' ∧
        ∀ x, X x → s'.mem x = s.mem x := by
  induction h with
  | block hb =>
    intro hA m hm
    obtain ⟨m', e, a⟩ := execBlock_unreached hb hA.unreached hm
    exact ⟨m', .block e, a, fun x hx => (execBlock_regions hb).2.2.2 x fun r hr hc =>
      hA.regions r (List.mem_append_right _ hr) x hc hx⟩
  | seq h₁ _ ih₁ ih₂ =>
    intro hA m hm
    obtain ⟨m₁, e₁, a₁, k₁⟩ := ih₁ hA hm
    have r := Exec.rdwr h₁
    obtain ⟨m₂, e₂, a₂, k₂⟩ := ih₂ (hA.congr r.1 r.2.1 r.2.2) a₁
    exact ⟨m₂, .seq e₁ e₂, a₂, fun x hx => (k₂ x hx).trans (k₁ x hx)⟩
  | iteT hc _ ih =>
    intro hA m hm
    obtain ⟨m', e, a⟩ := ih hA hm
    exact ⟨m', .iteT ((eval_withMem _ _ _).trans hc) e, a⟩
  | iteF hc _ ih =>
    intro hA m hm
    obtain ⟨m', e, a⟩ := ih hA hm
    exact ⟨m', .iteF ((eval_withMem _ _ _).trans hc) e, a⟩
  | loopExit _ hc ih =>
    intro hA m hm
    obtain ⟨m', e, a⟩ := ih hA hm
    exact ⟨m', .loopExit e ((eval_withMem _ _ _).trans hc), a⟩
  | loopNext h₁ hc _ ih₁ ih₂ =>
    intro hA m hm
    obtain ⟨m₁, e₁, a₁, k₁⟩ := ih₁ hA hm
    have r := Exec.rdwr h₁
    obtain ⟨m₂, e₂, a₂, k₂⟩ := ih₂ (hA.congr r.1 r.2.1 r.2.2) a₁
    exact ⟨m₂, .loopNext e₁ ((eval_withMem _ _ _).trans hc) e₂, a₂, fun x hx => (k₂ x hx).trans (k₁ x hx)⟩
  | @call name _ _ _ _ _ _ hc hb hr ih =>
    intro hA m hm
    obtain ⟨ec, r1, r2, r3, r4⟩ := call_withMem hc m
    obtain ⟨m', e, a, k⟩ := ih (hA.congr r1 r2 r3) (r4 ▸ hm)
    obtain ⟨er, rfl⟩ := ret_withMem hr m m'
    have ex := Exec.call (M := isa) (name := name) ec e er
    exact ⟨m', ex, a, fun x hx => (k x hx).trans (by rw [r4])⟩
  | @frame _ _ _ _ _ _ _ _ hp hb hq ih =>
    intro hA m hm
    obtain ⟨m₁, e₁, a₁, hA₁, k₁, hX⟩ := push_above hA hm hp
    obtain ⟨m₂, e₂, a₂, k₂⟩ := ih hA₁ a₁
    have r := Exec.rdwr hb
    obtain ⟨m', e', a'⟩ := pop_unreached (m₁ := m₁) (hA₁.congr r.1 r.2.1 r.2.2).unreached a₂ hX hq
    refine ⟨m', ?_, a', fun x hx => (pop_above hA hp hq x hx).trans ((k₂ x hx).trans (k₁ x hx))⟩
    have ex := Exec.frame (M := isa) (i := _) (j := _) e₁ e₂ e'
    simpa only [isa, addrs_withMem] using ex
  | @icall i _ _ next s _ _ _ _ hi hc hb hr ih =>
    intro hA m hm
    obtain ⟨ec, r1, r2, r3, r4⟩ := call_withMem hc m
    obtain ⟨m', e, a, k⟩ := ih (hA.congr r1 r2 r3) (r4 ▸ hm)
    obtain ⟨er, rfl⟩ := ret_withMem hr m m'
    have ex := Exec.icall (M := isa) (next := next) ((icall_withMem _ _ m).trans hi) ec e er
    have e₁ : isa.addrs i (s.withMem m) = isa.addrs i s := addrs_withMem _ _ _
    rw [e₁] at ex
    exact ⟨m', ex, a, fun x hx => (k x hx).trans (by rw [r4])⟩
  | icallNext hi hn _ ih =>
    intro hA m hm
    obtain ⟨m', e, a⟩ := ih hA hm
    exact ⟨m', .icallNext ((icall_withMem _ _ m).trans hi) hn e, a⟩

end

/-! ## The run of a framed function -/

/-- The state `framed`'s code is verified from: the caller's `s`, with the
stack pointer below the frame record and the frame pointer at it. The record
is in none of its regions, and its memory does not have it. -/
def inner (s : State) : State :=
  { s with sp := s.sp - BitVec.ofNat 64 16
           gpr := fun r => if r = .x29 then s.sp - BitVec.ofNat 64 16 else s.gpr r }

/-- The bytes of `framed`'s record, when it is called from `s`. -/
abbrev record (s : State) : Region := ⟨s.sp - BitVec.ofNat 64 16, 16⟩

/-- The memory of `s` with `framed`'s record. -/
def withRecord (s : State) : Mem :=
  (s.mem.write (s.sp - BitVec.ofNat 64 16) 8 (s.gpr .x29)).write (s.sp - BitVec.ofNat 64 16 + 8) 8 (s.gpr .x30)

/-- What the code in `framed`'s frame may access of it: nothing. -/
abbrev noBytes (s : State) : Region := pairRegion .x29 (s.sp - BitVec.ofNat 64 16) 16

/-- The state `framed`'s push leaves, when it is called from `s`. -/
def recordPushed (s : State) : State :=
  { s with sp := s.sp - BitVec.ofNat 64 16, mem := withRecord s, wr := noBytes s :: s.wr }

/-- The state `framed` returns in, called from `s`, when its code ends in `u`
from `inner s`, with the memory `m`. -/
def framedEnd (s u : State) (m : Mem) : State :=
  { u with
    gpr := fun r => if r = .x30 then s.gpr .x30 else if r = .x29 then s.gpr .x29 else u.gpr r
    sp := s.sp, rd := s.rd, wr := s.wr, mem := m
    unknowns := fun n => u.unknowns (n + 4) }

theorem withRecord_off (s : State) (x : Addr) (hx : ¬ (record s).Contains x 1) : withRecord s x = s.mem x := by
  simp only [withRecord, Mem.write]
  simp only [Region.Contains] at hx
  rw [ite_eq_right (by bv_omega), ite_eq_right (by bv_omega)]

/-- A run of `c` from `inner s` is a run of `framed c` from `s`, with the
addresses of the record around its trace, which returns with the caller's
`x29`, `x30` and stack pointer, every other register as `c` left it, and the
memory as `c` left it, but the record's bytes, which are lost. -/
theorem framed_run {c : Prog isa} {s u : State} {t : List Leak} (hsp : 16 ≤ s.sp.toNat)
    (hd : ∀ r ∈ s.rd ++ s.wr, (record s).Disjoint r) (he : Exec isa c (inner s) t u) :
    ∃ m, Exec isa (framed c) s
        ((addrs (.pushPair .x29 .x30 16) s).map .addr ++ t ++ (addrs (.popPair .x29 .x30 16) u).map .addr)
        (framedEnd s u m) ∧
      ∀ x, m x = if (record s).Contains x 1 then
        lose (withRecord s) (s.sp - BitVec.ofNat 64 16) 16 u.unknowns x else u.mem x := by
  have hA : Above (fun x => (record s).Contains x 1) (inner s) := ⟨fun r hr x hx hX => hd r hr x hX hx, fun x hx => by
    change (s.sp - BitVec.ofNat 64 16).toNat ≤ x.toNat
    simp only [Region.Contains] at hx
    have := s.sp.isLt
    bv_omega⟩
  obtain ⟨m, e, a, -⟩ := Exec.above he hA (m := withRecord s) fun x hx => (withRecord_off s x hx).symm
  -- The record is as the push stored it.
  have k : ∀ x, (record s).Contains x 1 → m x = withRecord s x :=
    (Exec.above e (hA.congr rfl rfl rfl) (m := withRecord s) fun _ _ => rfl).choose_spec.2.2
  obtain ⟨hr, hw, hs⟩ := Exec.rdwr he
  have hs' : u.sp = s.sp - BitVec.ofNat 64 16 := hs
  have hpush : isa.push (.pushPair .x29 .x30 16) s = some (recordPushed s) :=
    ite_eq_left ⟨by decide, by decide, by decide, hsp⟩
  have hblk : Exec isa (.block [.addSp .x29 0]) (recordPushed s) []
      (((inner s).withMem (withRecord s)).withRegions s.rd (noBytes s :: s.wr)) :=
    .block (by
      simp only [execBlock, isa, reduceExec, show (0 : Nat) < 4096 by decide, ite_true, Option.map_some,
        addrs, List.map_nil, List.append_nil, State.write, recordPushed, noBytes, BitVec.add_zero, BitVec.setWidth_eq]
      rfl)
  have hwid := Exec.widen e (rd := s.rd) (wr := noBytes s :: s.wr)
    (Covers.append (Covers.refl _) (Covers.of_mem fun r hr => List.mem_cons_of_mem _ hr))
    (Covers.of_mem fun r hr => List.mem_cons_of_mem _ hr)
  have hread₁ : m.read (s.sp - BitVec.ofNat 64 16) 8 = s.gpr .x29 := by
    refine Mem.read_eq_of_bytes fun i hi => ?_
    rw [k _ (by simp only [Region.Contains]; bv_omega)]
    simp only [withRecord, Mem.write]
    rw [ite_eq_right (by bv_omega), Mem.sub_ofNat_toNat _ (by omega_using [hi]), ite_eq_left hi]
  have hread₂ : m.read (s.sp - BitVec.ofNat 64 16 + 8) 8 = s.gpr .x30 := by
    refine Mem.read_eq_of_bytes fun i hi => ?_
    rw [k _ (by simp only [Region.Contains]; bv_omega)]
    simp only [withRecord, Mem.write]
    rw [Mem.sub_ofNat_toNat _ (by omega_using [hi]), ite_eq_left hi]
  refine ⟨lose m (s.sp - BitVec.ofNat 64 16) 16 u.unknowns, ?_, fun x => ?_⟩
  · have hpop : isa.pop (.popPair .x29 .x30 16) (recordPushed s)
        ((u.withMem m).withRegions s.rd (noBytes s :: s.wr)) =
        some (framedEnd s u (lose m (s.sp - BitVec.ofNat 64 16) 16 u.unknowns)) := by
      simp only [isa, pop, State.withRegions, State.withMem, recordPushed, noBytes, hs', List.head?_cons, List.tail_cons,
        ne_eq, reduceCtorEq, not_false_eq_true, Nat.le_refl, Nat.reduceLeDiff, Nat.reduceMod, and_self, ite_true,
        BitVec.sub_add_cancel, hread₁, hread₂, State.write, BitVec.setWidth_eq, framedEnd, Nat.reduceDiv]
    have hex := Exec.frame hpush (Exec.seq hblk hwid) hpop
    exact hex
  · simp only [lose]
    by_cases hx : (record s).Contains x 1
    · have hx' : (x - (s.sp - BitVec.ofNat 64 16)).toNat < 16 := hx
      simp only [hx, hx', ite_true, k x hx]
    · have hx' : ¬ (x - (s.sp - BitVec.ofNat 64 16)).toNat < 16 := hx
      simp only [hx, hx', ite_false]
      exact (a x hx).symm

/-! ## The run of a function in a frame of Go's

Its frame record is not above the stack pointer of the code in the frame: the
caller's frame pointer is in the word below it. Code whose own frames are all
Go's (`tight`) leaves that word alone, as Go's functions do for each other. -/

/-- Whether every frame of the code, those of the functions it calls included,
is one of Go's: its highest word is not the frame's. -/
def tight : Prog isa → Bool
  | .block _ => true
  | .seq a b | .ite _ a b => tight a && tight b
  | .loop b _ | .call _ b => tight b
  | .frame (.strLrPre _) _ (.ldrLrPost _) => true
  | .frame .. => false
  | .icall _ _ b nx => tight b && tight nx

/-- No byte of `X` is in a region `s` permits, and all are at or above the word
below its stack pointer. -/
structure Near (X : Addr → Prop) (s : State) : Prop where
  regions : ∀ r ∈ s.rd ++ s.wr, ∀ x, r.Contains x 1 → ¬ X x
  sp : ∀ x, X x → s.sp.toNat ≤ x.toNat + 8

theorem Near.congr {X : Addr → Prop} {s s' : State} (h : Near X s) (hr : s'.rd = s.rd) (hw : s'.wr = s.wr)
    (hs : s'.sp = s.sp) : Near X s' :=
  ⟨by rw [hr, hw]; exact h.regions, by rw [hs]; exact h.sp⟩

/-- `Exec.above` for code whose frames are all Go's, which leaves the word below
its stack pointer alone. -/
theorem Exec.near {X : Addr → Prop} {c : Prog isa} {s s' : State} {t : List Leak} (h : Exec isa c s t s') :
    tight c = true → Near X s → ∀ {m : Mem}, AgreeOff X s.mem m →
      ∃ m', Exec isa c (s.withMem m) t (s'.withMem m') ∧ AgreeOff X s'.mem m' ∧
        ∀ x, X x → m' x = m x := by
  induction h with
  | @block is s s' t hb =>
    intro _ hA m hm
    have hU : Unreached X 0 s := ⟨hA.regions, Nat.zero_le _, fun x hx => by
      simp only [Region.Contains] at hx; omega_using [hx]⟩
    obtain ⟨m', e, a⟩ := execBlock_unreached hb hU hm
    exact ⟨m', .block e, a, fun x hx => (execBlock_regions e).2.2.2 x fun r hr hc =>
      hA.regions r (List.mem_append_right _ hr) x hc hx⟩
  | seq h₁ _ ih₁ ih₂ =>
    intro ht hA m hm
    simp only [tight, Bool.and_eq_true] at ht
    obtain ⟨m₁, e₁, a₁, k₁⟩ := ih₁ ht.1 hA hm
    have r := Exec.rdwr h₁
    obtain ⟨m₂, e₂, a₂, k₂⟩ := ih₂ ht.2 (hA.congr r.1 r.2.1 r.2.2) a₁
    exact ⟨m₂, .seq e₁ e₂, a₂, fun x hx => (k₂ x hx).trans (k₁ x hx)⟩
  | iteT hc _ ih =>
    intro ht hA m hm
    simp only [tight, Bool.and_eq_true] at ht
    obtain ⟨m', e, a⟩ := ih ht.1 hA hm
    exact ⟨m', .iteT ((eval_withMem _ _ _).trans hc) e, a⟩
  | iteF hc _ ih =>
    intro ht hA m hm
    simp only [tight, Bool.and_eq_true] at ht
    obtain ⟨m', e, a⟩ := ih ht.2 hA hm
    exact ⟨m', .iteF ((eval_withMem _ _ _).trans hc) e, a⟩
  | loopExit _ hc ih =>
    intro ht hA m hm
    obtain ⟨m', e, a⟩ := ih ht hA hm
    exact ⟨m', .loopExit e ((eval_withMem _ _ _).trans hc), a⟩
  | loopNext h₁ hc _ ih₁ ih₂ =>
    intro ht hA m hm
    obtain ⟨m₁, e₁, a₁, k₁⟩ := ih₁ ht hA hm
    have r := Exec.rdwr h₁
    obtain ⟨m₂, e₂, a₂, k₂⟩ := ih₂ ht (hA.congr r.1 r.2.1 r.2.2) a₁
    exact ⟨m₂, .loopNext e₁ ((eval_withMem _ _ _).trans hc) e₂, a₂, fun x hx => (k₂ x hx).trans (k₁ x hx)⟩
  | @call name _ _ _ _ _ _ hc hb hr ih =>
    intro ht hA m hm
    obtain ⟨ec, r1, r2, r3, r4⟩ := call_withMem hc m
    obtain ⟨m', e, a, k⟩ := ih ht (hA.congr r1 r2 r3) (r4 ▸ hm)
    obtain ⟨er, rfl⟩ := ret_withMem hr m m'
    have ex := Exec.call (M := isa) (name := name) ec e er
    exact ⟨m', ex, a, k⟩
  | @frame i j b s s₁ s₂ s' _ hp hb hq _ =>
    intro ht hA m hm
    unfold tight at ht
    split at ht <;> first | cases ht; done | skip
    all_goals rename_i heq; cases heq
    rename_i n n'
    simp only [isa, push] at hp
    split at hp <;> [rename_i hc; cases hp]
    have hn := toNat_sub_ofNat' hc.2.2.2
    have hsp := s.sp.isLt
    obtain rfl := Option.some.inj hp
    have hlow : ∀ x, (Region.mk (s.sp - BitVec.ofNat 64 n) (n - 8)).Contains x 1 → ¬ X x := fun x hx hX => by
      have := hA.sp x hX
      simp only [Region.Contains] at hx
      bv_omega
    have hA₁ : Above X
        { s with sp := s.sp - BitVec.ofNat 64 n, mem := s.mem.write (s.sp - BitVec.ofNat 64 n) 8 (s.gpr .x30), wr := ⟨s.sp - BitVec.ofNat 64 n + 8, n - 16⟩ :: s.wr } := by
      refine ⟨fun r hr x hx => ?_, fun x hx => ?_⟩
      · rcases List.mem_append.mp hr with hr | hr
        · exact hA.regions r (List.mem_append_left _ hr) x hx
        rcases List.mem_cons.mp hr with rfl | hr
        · refine hlow x ?_
          simp only [Region.Contains] at hx ⊢
          bv_omega
        · exact hA.regions r (List.mem_append_right _ hr) x hx
      · have := hA.sp x hx
        show (s.sp - BitVec.ofNat 64 n).toNat ≤ _
        omega_using [this, hn, hc]
    obtain ⟨m₂, e₂, a₂, -⟩ := Exec.above hb hA₁ (hm.write (s.sp - BitVec.ofNat 64 n) 8 (s.gpr .x30))
    have k₂ := (Exec.above e₂ (hA₁.congr rfl rfl rfl) (m := m.write (s.sp - BitVec.ofNat 64 n) 8 (s.gpr .x30)) fun _ _ => rfl).choose_spec.2.2
    simp only [isa, pop] at hq
    split at hq <;> [rename_i hq'; cases hq]
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hq'
    have hnn : n - 16 = n' - 16 := congrArg Region.len (Option.some.inj h₆)
    obtain rfl : n = n' := by omega_using [hnn, h₁, hc]
    have h₄' : s₂.sp = s.sp - BitVec.ofNat 64 n := h₄
    obtain rfl := Option.some.inj hq
    refine ⟨lose m₂ s₂.sp (n - 8) s₂.unknowns, ?_, a₂.lose _ _ _, fun x hx => ?_⟩
    · have hr : s₂.mem.read s₂.sp 8 = m₂.read s₂.sp 8 := read_agree a₂ fun x hx => hlow x (by
        rw [← h₄']; simp only [Region.Contains] at hx ⊢; omega_using [hx, h₁])
      have hp' : isa.push (.strLrPre n) (s.withMem m) = some (State.withMem
          { s with sp := s.sp - BitVec.ofNat 64 n, mem := s.mem.write (s.sp - BitVec.ofNat 64 n) 8 (s.gpr .x30), wr := ⟨s.sp - BitVec.ofNat 64 n + 8, n - 16⟩ :: s.wr }
          (m.write (s.sp - BitVec.ofNat 64 n) 8 (s.gpr .x30))) := ite_eq_left hc
      have ex := Exec.frame (M := isa) (j := .ldrLrPost n) hp' e₂ (ite_eq_left ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩)
      simp only [isa, addrs_withMem] at ex
      refine cast (congrArg (Exec isa _ _ _) ?_) ex
      simp only [State.withMem, State.write, hr]
    · have hx' : ¬ (x - s₂.sp).toNat < n - 8 := fun h => hlow x (by rw [← h₄']; exact h) hx
      simp only [lose, hx', ite_false]
      refine (k₂ x hx).trans ?_
      simp only [State.withMem, Mem.write]
      refine ite_eq_right fun h => hlow x ?_ hx
      simp only [Region.Contains]
      omega_using [h, hc]
  | @icall i _ _ next s _ _ _ _ hi hc hb hr ih =>
    intro ht hA m hm
    simp only [tight, Bool.and_eq_true] at ht
    obtain ⟨ec, r1, r2, r3, r4⟩ := call_withMem hc m
    obtain ⟨m', e, a, k⟩ := ih ht.1 (hA.congr r1 r2 r3) (r4 ▸ hm)
    obtain ⟨er, rfl⟩ := ret_withMem hr m m'
    have ex := Exec.icall (M := isa) (next := next) ((icall_withMem _ _ m).trans hi) ec e er
    have e₁ : isa.addrs i (s.withMem m) = isa.addrs i s := addrs_withMem _ _ _
    rw [e₁] at ex
    exact ⟨m', ex, a, k⟩
  | icallNext hi hn _ ih =>
    intro ht hA m hm
    obtain ⟨m', e, a⟩ := ih (Bool.and_eq_true_iff.mp ht).2 hA hm
    exact ⟨m', .icallNext ((icall_withMem _ _ m).trans hi) hn e, a⟩

/-- How far below the caller's stack pointer the frame record of `framedAs` is. -/
def recOff : Bool → Nat
  | false => 16
  | true => 24

/-- How many unknowns the pops of `framedAs` use. -/
def recShift : Bool → Nat
  | false => 4
  | true => 6

/-- `inner`, for `framedAs`: the frame pointer is at the record. -/
def innerAs (go : Bool) (s : State) : State :=
  { s with sp := s.sp - BitVec.ofNat 64 16
           gpr := fun r => if r = .x29 then s.sp - BitVec.ofNat 64 (recOff go) else s.gpr r }

/-- The bytes of the record of `framedAs`. -/
abbrev recordAs (go : Bool) (s : State) : Region := ⟨s.sp - BitVec.ofNat 64 (recOff go), 16⟩

/-- The memory of `s` with the record of `framedAs`. -/
def withRecordAs (go : Bool) (s : State) : Mem :=
  (s.mem.write (s.sp - BitVec.ofNat 64 (recOff go)) 8 (s.gpr .x29)).write (s.sp - BitVec.ofNat 64 (recOff go) + 8) 8 (s.gpr .x30)

/-- `framedEnd`, for `framedAs`. -/
def framedEndAs (go : Bool) (s u : State) (m : Mem) : State :=
  { u with
    gpr := fun r => if r = .x30 then s.gpr .x30 else if r = .x29 then s.gpr .x29 else u.gpr r
    sp := s.sp, rd := s.rd, wr := s.wr, mem := m
    unknowns := fun n => u.unknowns (n + recShift go) }

/-- The addresses the pushes of `framedAs` access, from the stack pointer `p`. -/
def openLeak (go : Bool) (p : BitVec 64) : List Leak := match go with
  | false => [.addr (p - BitVec.ofNat 64 16), .addr (p - BitVec.ofNat 64 16 + 8)]
  | true => [.addr (p - BitVec.ofNat 64 16), .addr (p - BitVec.ofNat 64 16 - 8)]

/-- And those its pops do. -/
def closeLeak (go : Bool) (p : BitVec 64) : List Leak := match go with
  | false => [.addr (p - BitVec.ofNat 64 16), .addr (p - BitVec.ofNat 64 16 + 8)]
  | true => [.addr (p - BitVec.ofNat 64 16 - 8), .addr (p - BitVec.ofNat 64 16)]

theorem withRecordAs_off (go : Bool) (s : State) (x : Addr) (hx : ¬ (recordAs go s).Contains x 1) :
    withRecordAs go s x = s.mem x := by
  simp only [withRecordAs, Mem.write]
  simp only [Region.Contains] at hx
  rw [ite_eq_right (by bv_omega), ite_eq_right (by bv_omega)]

/-- `framed_run` for a frame of Go's around code whose frames are Go's. -/
theorem goFramed_run {c : Prog isa} {s u : State} {t : List Leak} (ht : tight c = true) (hsp : 32 ≤ s.sp.toNat)
    (hd : ∀ r ∈ s.rd ++ s.wr, (recordAs true s).Disjoint r) (he : Exec isa c (innerAs true s) t u) :
    ∃ m, Exec isa (goFramed c) s (openLeak true s.sp ++ t ++ closeLeak true s.sp) (framedEndAs true s u m) ∧
      ∀ x, m x = if (recordAs true s).Contains x 1 then
        lose (withRecordAs true s) (s.sp - BitVec.ofNat 64 24) 16 u.unknowns x else u.mem x := by
  have hlt := s.sp.isLt
  have hA : Near (fun x => (recordAs true s).Contains x 1) (innerAs true s) := ⟨fun r hr x hx hX => hd r hr x hX hx, fun x hx => by
    change (s.sp - BitVec.ofNat 64 16).toNat ≤ x.toNat + 8
    simp only [Region.Contains, recOff] at hx
    bv_omega⟩
  obtain ⟨m, e, a, k⟩ := Exec.near he ht hA (m := withRecordAs true s) fun x hx => (withRecordAs_off true s x hx).symm
  obtain ⟨hr, hw, hs⟩ := Exec.rdwr he
  have hs' : u.sp = s.sp - BitVec.ofNat 64 16 := hs
  have h8 : s.sp - BitVec.ofNat 64 16 - 8 = s.sp - BitVec.ofNat 64 24 := by bv_omega
  have h8' : s.sp - BitVec.ofNat 64 24 + 8 = s.sp - BitVec.ofNat 64 16 := by bv_omega
  have hrec : withRecordAs true s = (s.mem.write (s.sp - BitVec.ofNat 64 24) 8 (s.gpr .x29)).write
      (s.sp - BitVec.ofNat 64 16) 8 (s.gpr .x30) := by rw [← h8']; rfl
  have hread₁ : m.read (s.sp - BitVec.ofNat 64 24) 8 = s.gpr .x29 := by
    refine Mem.read_eq_of_bytes fun i hi => ?_
    rw [k _ (by simp only [Region.Contains, recOff]; bv_omega)]
    rw [hrec]; simp only [Mem.write]
    rw [ite_eq_right (by bv_omega), Mem.sub_ofNat_toNat _ (by omega_using [hi]), ite_eq_left hi]
  have hread₂ : m.read (s.sp - BitVec.ofNat 64 16) 8 = s.gpr .x30 := by
    refine Mem.read_eq_of_bytes fun i hi => ?_
    rw [k _ (by simp only [Region.Contains, recOff]; bv_omega)]
    rw [hrec]; simp only [Mem.write]
    rw [Mem.sub_ofNat_toNat _ (by omega_using [hi]), ite_eq_left hi]
  have hread₃ : ∀ w, (lose m (s.sp - BitVec.ofNat 64 24) 8 w).read (s.sp - BitVec.ofNat 64 16) 8 = s.gpr .x30 := fun w => by
    rw [← hread₂]
    refine Mem.read_congr fun i hi => ?_
    simp only [lose]
    exact ite_eq_right (by bv_omega)
  -- The two regions of the frames, both of no bytes.
  obtain ⟨n₁, hn₁⟩ : ∃ n₁ : Region, n₁ = ⟨s.sp - BitVec.ofNat 64 16 + 8, 0⟩ := ⟨_, rfl⟩
  obtain ⟨n₂, hn₂⟩ : ∃ n₂ : Region, n₂ = ⟨s.sp - BitVec.ofNat 64 16, 0⟩ := ⟨_, rfl⟩
  have hpush₁ : isa.push (.strLrPre 16) s = some { s with
      sp := s.sp - BitVec.ofNat 64 16, mem := s.mem.write (s.sp - BitVec.ofNat 64 16) 8 (s.gpr .x30), wr := n₁ :: s.wr } := by
    rw [hn₁]; exact ite_eq_left ⟨by decide, by decide, by decide, by omega_using [hsp]⟩
  have hsw : (s.mem.write (s.sp - BitVec.ofNat 64 16) 8 (s.gpr .x30)).write (s.sp - BitVec.ofNat 64 24) 8 (s.gpr .x29) =
      withRecordAs true s := by
    funext x
    rw [hrec]; simp only [Mem.write]
    by_cases h₁ : (x - (s.sp - BitVec.ofNat 64 24)).toNat < 8
    · have h₂ : ¬ (x - (s.sp - BitVec.ofNat 64 16)).toNat < 8 := by bv_omega
      simp only [h₁, h₂, ite_true, ite_false]
    · simp only [h₁, ite_false]
  have hpush₂ : isa.push .sturFp { s with
      sp := s.sp - BitVec.ofNat 64 16, mem := s.mem.write (s.sp - BitVec.ofNat 64 16) 8 (s.gpr .x30), wr := n₁ :: s.wr } =
      some { s with sp := s.sp - BitVec.ofNat 64 16, mem := withRecordAs true s, wr := n₂ :: n₁ :: s.wr } := by
    rw [hn₂, ← hsw, ← h8]
    exact ite_eq_left (by show 8 ≤ (s.sp - BitVec.ofNat 64 16).toNat; bv_omega)
  have hblk : Exec isa (.block [.subSp .x29 8])
      { s with sp := s.sp - BitVec.ofNat 64 16, mem := withRecordAs true s, wr := n₂ :: n₁ :: s.wr } []
      (((innerAs true s).withMem (withRecordAs true s)).withRegions s.rd (n₂ :: n₁ :: s.wr)) :=
    .block (by
      simp only [execBlock, isa, reduceExec, show (8 : Nat) < 4096 by decide, ite_true, Option.map_some,
        addrs, List.map_nil, List.append_nil, State.write, BitVec.setWidth_eq]
      simp only [show s.sp - BitVec.ofNat 64 16 - BitVec.ofNat 64 8 = s.sp - BitVec.ofNat 64 24 from h8]
      rfl)
  have hwid := Exec.widen e (rd := s.rd) (wr := n₂ :: n₁ :: s.wr)
    (Covers.append (Covers.refl _) (Covers.of_mem fun r hr => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
    (Covers.of_mem fun r hr => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
  have hpop₂ : isa.pop .ldurFp { s with sp := s.sp - BitVec.ofNat 64 16, mem := withRecordAs true s, wr := n₂ :: n₁ :: s.wr }
      ((u.withMem m).withRegions s.rd (n₂ :: n₁ :: s.wr)) = some { u with
        gpr := fun r => if r = .x29 then s.gpr .x29 else u.gpr r
        mem := lose m (s.sp - BitVec.ofNat 64 24) 8 u.unknowns
        unknowns := fun n => u.unknowns (n + 2), rd := s.rd, wr := n₁ :: s.wr } := by
    refine (ite_eq_left ⟨hs', rfl, by rw [hn₂]; rfl⟩).trans ?_
    simp only [State.withRegions, State.withMem, hs', h8, hread₁, State.write, BitVec.setWidth_eq, List.tail_cons]
  have hpop₁ : isa.pop (.ldrLrPost 16) { s with
      sp := s.sp - BitVec.ofNat 64 16, mem := s.mem.write (s.sp - BitVec.ofNat 64 16) 8 (s.gpr .x30), wr := n₁ :: s.wr }
      { u with
        gpr := fun r => if r = .x29 then s.gpr .x29 else u.gpr r
        mem := lose m (s.sp - BitVec.ofNat 64 24) 8 u.unknowns
        unknowns := fun n => u.unknowns (n + 2), rd := s.rd, wr := n₁ :: s.wr } =
      some (framedEndAs true s u (lose (lose m (s.sp - BitVec.ofNat 64 24) 8 u.unknowns) (s.sp - BitVec.ofNat 64 16) 8
        fun n => u.unknowns (n + 2))) := by
    refine (ite_eq_left ⟨by decide, by decide, by decide, hs', rfl, by rw [hn₁]; rfl⟩).trans ?_
    simp only [hs', hread₃, State.write, BitVec.setWidth_eq, List.tail_cons, framedEndAs, recShift, BitVec.sub_add_cancel,
      Nat.reduceDiv, Nat.reduceSub, Nat.add_assoc, Nat.reduceAdd]
  refine ⟨lose (lose m (s.sp - BitVec.ofNat 64 24) 8 u.unknowns) (s.sp - BitVec.ofNat 64 16) 8
    fun n => u.unknowns (n + 2), ?_, fun x => ?_⟩
  · have hex := Exec.frame hpush₁ (Exec.frame hpush₂ (Exec.seq hblk hwid) hpop₂) hpop₁
    have ha : isa.addrs (.strLrPre 16) s = [s.sp - BitVec.ofNat 64 16] := rfl
    simp only [isa, addrs, List.map_cons, List.map_nil, hs', List.nil_append, State.withRegions, State.withMem] at hex
    simp only [openLeak, closeLeak]
    simpa only [goFramed, List.append_assoc, List.cons_append, List.nil_append] using hex
  · by_cases hx : (recordAs true s).Contains x 1
    · have hx' : (x - (s.sp - BitVec.ofNat 64 24)).toNat < 16 := hx
      rw [ite_eq_left hx]
      by_cases h₁ : (x - (s.sp - BitVec.ofNat 64 24)).toNat < 8
      · have h₂ : ¬ (x - (s.sp - BitVec.ofNat 64 16)).toNat < 8 := by bv_omega
        simp only [lose, h₁, h₂, hx', ite_true, ite_false, k x hx]
      · have h₂ : (x - (s.sp - BitVec.ofNat 64 16)).toNat < 8 := by bv_omega
        have h₃ : (x - (s.sp - BitVec.ofNat 64 24)).toNat = (x - (s.sp - BitVec.ofNat 64 16)).toNat + 8 := by bv_omega
        have h₄ : (x - (s.sp - BitVec.ofNat 64 24)).toNat / 8 = (x - (s.sp - BitVec.ofNat 64 16)).toNat / 8 + 1 := by
          rw [h₃]; exact Nat.add_div_right _ (by decide)
        have h₅ : (x - (s.sp - BitVec.ofNat 64 24)).toNat % 8 = (x - (s.sp - BitVec.ofNat 64 16)).toNat % 8 := by
          rw [h₃]; exact Nat.add_mod_right _ _
        simp only [lose, h₁, h₂, hx', ite_true, ite_false, k x hx, h₄, h₅, Nat.mul_add, Nat.mul_one, Nat.add_right_comm _ 1 2]
    · have hx' : ¬ (x - (s.sp - BitVec.ofNat 64 24)).toNat < 16 := hx
      have h₁ : ¬ (x - (s.sp - BitVec.ofNat 64 24)).toNat < 8 := by omega_using [hx']
      have h₂ : ¬ (x - (s.sp - BitVec.ofNat 64 16)).toNat < 8 := by bv_omega
      simp only [hx, lose, h₁, h₂, ite_false]
      exact (a x hx).symm

/-- `framed_run` for either frame. -/
theorem framedAs_run {go : Bool} {c : Prog isa} {s u : State} {t : List Leak} (ht : go = true → tight c = true)
    (hsp : 32 ≤ s.sp.toNat ∨ (go = false ∧ 16 ≤ s.sp.toNat))
    (hd : ∀ r ∈ s.rd ++ s.wr, (recordAs go s).Disjoint r) (he : Exec isa c (innerAs go s) t u) :
    ∃ m, Exec isa (framedAs go c) s (openLeak go s.sp ++ t ++ closeLeak go s.sp) (framedEndAs go s u m) ∧
      ∀ x, m x = if (recordAs go s).Contains x 1 then
        lose (withRecordAs go s) (s.sp - BitVec.ofNat 64 (recOff go)) 16 u.unknowns x else u.mem x := by
  cases go with
  | true => exact goFramed_run (ht rfl) (hsp.resolve_right (by simp only [reduceCtorEq, false_and, not_false_eq_true])) hd he
  | false =>
    obtain ⟨m, e, h⟩ := framed_run (by rcases hsp with h | ⟨-, h⟩ <;> omega_using [h]) hd he
    have hs' : u.sp = s.sp - BitVec.ofNat 64 16 := (Exec.rdwr he).2.2
    refine ⟨m, ?_, h⟩
    simp only [addrs, hs', List.map_cons, List.map_nil] at e
    exact e

/-! ## Calling conventions with all arguments in registers -/

/-- What `framed` needs of a calling convention, of functions whose arguments
are all in registers: that `inner s` is like `s`, with 16 bytes less of stack,
to the code it runs. -/
structure FrameAbi (A : Abi isa) : Prop where
  args : ∀ ws f, ws.length ≤ 8 → A.args ws = some f → ∀ s, f (inner s) = f s
  len : ∀ ws f, ws.length ≤ 8 → A.args ws = some f → ∀ s, (f s).length = ws.length
  area : ∀ ws s, ws.length ≤ 8 → A.argArea ws s = []
  reserved : ∀ n s, A.reserved n s = stackBelow s.sp n
  room : ∀ ws n s, ws.length ≤ 8 → A.wf ws n s → n = 0 ∨ n ≤ s.sp.toNat
  wf : ∀ ws n s, ws.length ≤ 8 → A.wf ws (n + 16) s → A.wf ws n (inner s)
  mono : ∀ ws n N s, ws.length ≤ 8 → n ≤ N → A.wf ws N s → A.wf ws n s
  /-- The regions `A` leaves out of `A.rd` (tables of constants) are apart
  from the stack. -/
  regions : ∀ ws n s, ws.length ≤ 8 → A.wf ws n s → ∀ r ∈ s.rd ++ s.wr,
    r ∈ A.rd s ++ A.wr s ∨ ∀ q ∈ stackBelow s.sp n, r.Disjoint q
  pub : ∀ s₁ s₂, A.pub s₁ s₂ → A.pub (inner s₁) (inner s₂)
  pubSp : ∀ s₁ s₂, A.pub s₁ s₂ → s₁.sp = s₂.sp
  mem : ∀ s, A.mem s = s.mem
  rd : ∀ s, A.rd (inner s) = A.rd s
  wr : ∀ s, A.wr s = s.wr
  ret : ∀ s, A.ret s = s.gpr .x0
  sym : ∀ f, A.sym = some f → ∀ s, f (inner s) = f s

theorem stackBelow_inner {s : State} {n : Nat} {r : Region} (h : ∀ q ∈ stackBelow s.sp (n + 16), q.Disjoint r) :
    ∀ q ∈ stackBelow (inner s).sp n, q.Disjoint r := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro q hq; cases hq
  · rw [stackBelow_pos _ hn]
    intro q hq
    simp only [List.mem_singleton] at hq; subst hq
    exact (h _ (by rw [stackBelow_pos _ (by omega_using [])]; exact List.mem_singleton_self _)).sub_left
      (below_below s.sp 16 n)

theorem FrameAbi.abi : FrameAbi abi where
  args ws f hk h s := by
    simp only [VG.AArch64.abi, show ws.length ≤ argRegs.length from hk, ite_true, Option.some.injEq] at h
    subst h
    refine List.map_congr_left fun q hq => ?_
    have : q ≠ .x29 := by rintro rfl; exact absurd (List.mem_of_mem_take hq) (by decide)
    simp only [inner, this, ite_false]
  len ws f hk h s := by
    simp only [VG.AArch64.abi, show ws.length ≤ argRegs.length from hk, ite_true, Option.some.injEq] at h
    subst h
    rw [List.length_map, List.length_take]; exact Nat.min_eq_left hk
  area ws s hk := by
    have : ws.length - argRegs.length = 0 := Nat.sub_eq_zero_of_le hk
    simp only [VG.AArch64.abi, this, ite_true]
  reserved _ _ := rfl
  room ws n s hk h := by
    simp only [VG.AArch64.abi, show ws.length ≤ argRegs.length from hk, ite_true] at h
    cases n with
    | zero => exact .inl rfl
    | succ n => exact .inr h
  wf ws n s hk h := by
    simp only [VG.AArch64.abi, show ws.length ≤ argRegs.length from hk, ite_true] at h ⊢
    have h' : n + 16 ≤ s.sp.toNat := h
    cases n with
    | zero => trivial
    | succ n =>
      change n + 1 ≤ (s.sp - BitVec.ofNat 64 16).toNat
      rw [toNat_sub_ofNat' (by omega_using [h'])]; omega_using [h']
  mono ws n N s hk hn h := by
    simp only [VG.AArch64.abi, show ws.length ≤ argRegs.length from hk, ite_true] at h ⊢
    cases n with
    | zero => trivial
    | succ n =>
      cases N with
      | zero => exact absurd hn (Nat.not_succ_le_zero _)
      | succ N => exact Nat.le_trans hn h
  regions _ _ _ _ _ r hr := .inl hr
  pub _ _ h := ⟨by show _ - _ = _ - _; rw [h.1], h.2⟩
  pubSp _ _ h := h.1
  mem _ := rfl
  rd _ := rfl
  wr _ := rfl
  ret _ := rfl
  sym f h _ := by cases h; rfl

theorem FrameAbi.withFns {A : Abi isa} (h : FrameAbi A) (fns : List String) : FrameAbi (A.withFns fns) := by
  cases fns with
  | nil => exact h
  | cons f fns => exact { h with
      pub := fun _ _ hp => ⟨h.pub _ _ hp.1, hp.2⟩
      pubSp := fun _ _ hp => h.pubSp _ _ hp.1 }

theorem FrameAbi.withConsts {A : Abi isa} (h : FrameAbi A) (cs : List (String × List (BitVec 64))) :
    FrameAbi (A.withConsts cs) := by
  unfold Abi.withConsts
  split
  · exact h
  · exact h
  · rename_i f hf _
    have hs := h.sym f hf
    exact { h with
      room := fun ws n s hk hw => h.room ws n s hk hw.1
      wf := fun ws n s hk hw => by
        obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hw
        refine ⟨h.wf ws n s hk h₁, by rw [h.rd, hs]; exact h₂, by rw [h.mem, hs]; rwa [h.mem] at h₃, ?_,
          by rw [hs]; exact h₅⟩
        rw [hs]
        intro t ht
        obtain ⟨p, q, r⟩ := h₄ t ht
        refine ⟨p, by rw [h.wr] at q ⊢; exact q, fun x hx => ?_⟩
        rw [h.reserved] at r hx
        exact (stackBelow_inner (fun y hy => (r y hy).symm) x hx).symm
      mono := fun ws n N s hk hn hw => by
        obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hw
        refine ⟨h.mono ws n N s hk hn h₁, h₂, h₃, fun t ht => ?_, h₅⟩
        obtain ⟨p, q, r⟩ := h₄ t ht
        refine ⟨p, q, fun x hx => ?_⟩
        rw [h.reserved] at r hx
        rcases Nat.eq_zero_or_pos n with rfl | h0
        · cases hx
        rw [stackBelow_pos _ h0, List.mem_singleton] at hx; subst hx
        refine (r _ (by rw [stackBelow_pos _ (by omega_using [h0, hn])]; exact List.mem_singleton_self _)).sub_right
          (below_sub hn ?_)
        rcases h.room _ _ _ hk h₁ with h' | h'
        · omega_using [h']
        · exact Nat.lt_of_le_of_lt h' s.sp.isLt
      regions := fun ws n s hk hw r hr => by
        obtain ⟨h₁, h₂, -, h₄, -⟩ := hw
        rcases h.regions ws n s hk h₁ r hr with hr | hr
        · rcases List.mem_append.mp hr with hr | hr
          · rw [← List.take_append_drop ((A.rd s).length - _) (A.rd s)] at hr
            rcases List.mem_append.mp hr with hr | hr
            · exact .inl (List.mem_append_left _ hr)
            · rw [h₂] at hr
              have := (h₄ r hr).2.2
              rw [h.reserved] at this
              exact .inr this
          · exact .inl (List.mem_append_right _ hr)
        · exact .inr hr
      pub := fun _ _ hp => ⟨h.pub _ _ hp.1, by rw [hs, hs]; exact hp.2⟩
      pubSp := fun _ _ hp => h.pubSp _ _ hp.1
      rd := fun s => by show List.take _ _ = List.take _ _; rw [h.rd] }

@[simp] theorem inner_mem (s : State) : (inner s).mem = s.mem := rfl

theorem words_inner (s : State) (T : FnTable) : T.words isa (inner s) = T.words isa s := rfl

theorem FrameAbi.withTables {A : Abi isa} (h : FrameAbi A) (sig : Sig) (hk : (sig.words A.ptrBits).length ≤ 8)
    (ts : List (String × List FnTable)) : FrameAbi (A.withTables sig ts) := by
  cases ts with
  | nil => exact h
  | cons t ts => exact { h with
      room := fun ws n s hk hw => h.room ws n s hk hw.1
      wf := fun ws n s hk hw => by
        obtain ⟨h₁, h₂, h₃⟩ := hw
        refine ⟨h.wf ws n s hk h₁, ?_, h₃⟩
        cases e : A.args ws with
        | none => rw [e] at h₂; exact h₂
        | some f =>
          simp only [e] at h₂ ⊢
          simpa only [h.args ws f hk e s, h.mem, words_inner, inner_mem] using h₂
      mono := fun ws n N s hk hn hw => ⟨h.mono ws n N s hk hn hw.1, hw.2⟩
      regions := fun ws n s hk hw => h.regions ws n s hk hw.1
      pub := fun s₁ s₂ hp => by
        obtain ⟨h₁, h₂, h₃⟩ := hp
        refine ⟨h.pub _ _ h₁, h₂, ?_⟩
        cases e : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) with
        | none => rw [e] at h₃; exact h₃
        | some f =>
          simp only [e] at h₃ ⊢
          simpa only [h.args _ f (by rw [List.length_map]; exact hk) e, h.mem, words_inner, inner_mem] using h₃
      pubSp := fun _ _ hp => h.pubSp _ _ hp.1 }

/-! ## The contract of a framed function -/

section
variable {A : Abi isa} {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
  {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
  {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}

/-- The postcondition `post` reads the memory on return only within the
function's buffers, given the precondition. -/
abbrev PostOut (A : Abi isa) (sig : Sig) (pre : Curry (sig.words A.ptrBits) (Mem → Prop))
    (post : sig.Post A.ptrBits) : Prop :=
  ∀ vs m m₁ m₂ r, vs.length = (sig.words A.ptrBits).length →
    Curry.apply (sig.words A.ptrBits) pre vs m →
    (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
    Curry.apply (sig.words A.ptrBits) post vs m m₁ r → Curry.apply (sig.words A.ptrBits) post vs m m₂ r

/-- What the precondition with 16 more bytes of stack gives of the frame
record: room for it, apart from every region of the caller's, and the
precondition of the code it surrounds. -/
theorem FrameAbi.contractPre (hA : FrameAbi A) (hk : (sig.words A.ptrBits).length ≤ 8) {s : State}
    (hs : (sig.contract A pre post wa (stack + 16) leak).pre s) :
    16 ≤ s.sp.toNat ∧ (∀ r ∈ s.rd ++ s.wr, (record s).Disjoint r) ∧
      (sig.contract A pre post wa stack leak).pre (inner s) := by
  have hk' : ((sig.words A.ptrBits).map (·.bits A.ptrBits)).length ≤ 8 := by rwa [List.length_map]
  simp only [Sig.contract] at hs ⊢
  cases e : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) with
  | none => rw [e] at hs; exact hs.elim
  | some f =>
    simp only [e, hA.area _ _ hk', List.map_nil, List.append_nil] at hs ⊢
    obtain ⟨hwf, hrd, hwr, hpw, hres, hnw, hpr⟩ := hs
    rw [hA.reserved] at hres
    have hroom : stack + 16 ≤ s.sp.toNat := by
      rcases hA.room _ _ _ hk' hwf with h | h
      · exact absurd h (Nat.succ_ne_zero _)
      · exact h
    have hsub : Region.Sub (record s) (below s.sp (stack + 16)) :=
      below_sub (by omega_using []) (Nat.lt_of_le_of_lt hroom s.sp.isLt)
    have hmem : below s.sp (stack + 16) ∈ stackBelow s.sp (stack + 16) := by
      rw [stackBelow_pos _ (by omega_using [])]; exact List.mem_singleton_self _
    refine ⟨Nat.le_trans (Nat.le_add_left _ _) hroom, fun r hr => ?_, hA.wf _ _ _ hk' hwf, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases hA.regions _ _ _ hk' hwf r hr with hr | hr
      · rw [hrd, hwr] at hr
        rcases List.mem_append.mp hr with hr | hr <;> obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr <;>
          exact (hres _ hmem a (List.mem_filter.mp ha).1).sub_left hsub
      · exact (hr _ hmem).symm.sub_left hsub
    · rw [hA.rd, hA.args _ f hk' e, hA.mem, inner_mem, ← hA.mem]; exact hrd
    · rw [hA.wr, hA.args _ f hk' e, hA.mem, inner_mem, ← hA.mem]; rw [hA.wr] at hwr; exact hwr
    · rw [hA.args _ f hk' e, hA.mem, inner_mem, ← hA.mem]; exact hpw
    · rw [hA.args _ f hk' e, hA.mem, inner_mem, ← hA.mem, hA.reserved]
      exact fun q hq a ha => stackBelow_inner (fun y hy => hres y hy a ha) q hq
    · rw [hA.args _ f hk' e, hA.mem, inner_mem, ← hA.mem]; exact hnw
    · rw [hA.args _ f hk' e, hA.mem, inner_mem, ← hA.mem]; exact hpr

/-- The public data with 16 more bytes of stack are public for the code the
frame record surrounds. -/
theorem FrameAbi.contractPub (hA : FrameAbi A) (hk : (sig.words A.ptrBits).length ≤ 8) {s₁ s₂ : State}
    (hp : (sig.contract A pre post wa (stack + 16) leak).pub s₁ s₂) :
    s₁.sp = s₂.sp ∧ (sig.contract A pre post wa stack leak).pub (inner s₁) (inner s₂) := by
  have hk' : ((sig.words A.ptrBits).map (·.bits A.ptrBits)).length ≤ 8 := by rwa [List.length_map]
  simp only [Sig.contract] at hp ⊢
  cases e : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) with
  | none => rw [e] at hp; exact hp.elim
  | some f =>
    simp only [e] at hp ⊢
    simp only [hA.args _ f hk' e, hA.mem, inner_mem] at hp ⊢
    obtain ⟨h₁, h₂⟩ := hp
    cases leak with
    | none => exact ⟨hA.pubSp _ _ h₁, hA.pub _ _ h₁, h₂⟩
    | some g => exact ⟨hA.pubSp _ _ h₁.1, ⟨hA.pub _ _ h₁.1, h₁.2⟩, h₂⟩

/-- A state that satisfies a contract satisfies it with less stack, if the
calling convention needs no more for it. -/
theorem preMono_of {n N : Nat} (hn : n ≤ N) {s : State} (hr : ∀ n, A.reserved n s = stackBelow s.sp n)
    (hw : A.wf ((sig.words A.ptrBits).map (·.bits A.ptrBits)) N s →
      (N = 0 ∨ N ≤ s.sp.toNat) ∧ A.wf ((sig.words A.ptrBits).map (·.bits A.ptrBits)) n s)
    (hs : (sig.contract A pre post wa N leak).pre s) : (sig.contract A pre post wa n leak).pre s := by
  simp only [Sig.contract] at hs ⊢
  cases e : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) with
  | none => rw [e] at hs; exact hs.elim
  | some f =>
    simp only [e] at hs ⊢
    obtain ⟨hwf, hrd, hwr, hpw, hres, h⟩ := hs
    refine ⟨(hw hwf).2, hrd, hwr, hpw, ?_, h⟩
    rw [hr] at hres ⊢
    refine fun r hr a ha => ?_
    rcases Nat.eq_zero_or_pos n with rfl | h0
    · cases hr
    rw [stackBelow_pos _ h0, List.mem_singleton] at hr; subst hr
    exact (hres _ (by rw [stackBelow_pos _ (by omega_using [h0, hn])]; exact List.mem_singleton_self _) a ha).sub_left
      (below_sub hn (by
        rcases (hw hwf).1 with h | h
        · omega_using [h]
        · exact Nat.lt_of_le_of_lt h s.sp.isLt))

/-- `preMono_of` when every argument is in a register. -/
theorem FrameAbi.preMono (hA : FrameAbi A) (hk : (sig.words A.ptrBits).length ≤ 8) {n N : Nat} (hn : n ≤ N)
    {s : State} (hs : (sig.contract A pre post wa N leak).pre s) : (sig.contract A pre post wa n leak).pre s := by
  have hk' : ((sig.words A.ptrBits).map (·.bits A.ptrBits)).length ≤ 8 := by rwa [List.length_map]
  exact preMono_of hn (fun n => hA.reserved n s) (fun h => ⟨hA.room _ _ _ hk' h, hA.mono _ _ _ s hk' hn h⟩) hs

/-- `preMono_of` for functions with arguments on the stack too. -/
theorem abi_preMono {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))} {n N : Nat} (hn : n ≤ N)
    {s : State} (hs : (sig.contract abi pre post wa N leak).pre s) : (sig.contract abi pre post wa n leak).pre s := by
  refine preMono_of hn (fun _ => rfl) (fun h => ?_) hs
  have hm : ∀ N, (match N with | 0 => True | N => N ≤ s.sp.toNat) → N = 0 ∨ N ≤ s.sp.toNat := by
    intro N h; split at h
    · exact .inl rfl
    · exact .inr h
  have hm' : ∀ n, n ≤ N → (N = 0 ∨ N ≤ s.sp.toNat) → (match n with | 0 => True | n => n ≤ s.sp.toNat) := by
    intro n hn h; split
    · trivial
    · omega_using [h, hn]
  simp only [abi] at h ⊢
  split at h
  · next hk => rw [ite_eq_left hk]; exact ⟨hm _ h, hm' _ hn (hm _ h)⟩
  · next hk => rw [ite_eq_right hk]; exact ⟨hm _ h.1, hm' _ hn (hm _ h.1), h.2⟩

/-- What the postcondition of a framed function needs: that of the code the
frame record surrounds is still one when the record's bytes change. -/
abbrev PostKept (k k' : Contract isa) : Prop :=
  ∀ (s u : State) (m : Mem), k'.pre s → k.post (inner s) u →
    (∀ x, ¬ (record s).Contains x 1 → m x = u.mem x) → k'.post s (framedEnd s u m)

/-- The postcondition of the code the frame record surrounds gives that of
the framed function, if it reads the memory on return only within the
function's buffers. -/
theorem FrameAbi.kept_of_out (hA : FrameAbi A) (hk : (sig.words A.ptrBits).length ≤ 8) (hpost : PostOut A sig pre post) :
    PostKept (sig.contract A pre post wa stack leak) (sig.contract A pre post wa (stack + 16) leak) := by
  intro s u m hs hq hm
  have hk' : ((sig.words A.ptrBits).map (·.bits A.ptrBits)).length ≤ 8 := by rwa [List.length_map]
  simp only [Sig.contract] at hs hq ⊢
  cases e : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) with
  | none => rw [e] at hs; exact hs.elim
  | some f =>
    simp only [e] at hs hq ⊢
    simp only [hA.args _ f hk' e, hA.mem, hA.ret, inner_mem] at hs hq ⊢
    obtain ⟨hwf, -, -, -, hres, -, hpr⟩ := hs
    rw [hA.reserved] at hres
    refine hpost _ _ _ _ _ ((hA.len _ f hk' e s).trans (List.length_map _)) (by
      cases h : A.alignsBufs with
      | true => rw [h] at hpr; exact hpr.1
      | false => rw [h] at hpr; exact hpr) (fun b hb a ha => ?_) hq
    have hroom : stack + 16 ≤ s.sp.toNat := by
      rcases hA.room _ _ _ hk' hwf with h | h
      · exact absurd h (Nat.succ_ne_zero _)
      · exact h
    exact (hm a fun hc => hres _ (by rw [stackBelow_pos _ (by omega_using [])]; exact List.mem_singleton_self _) b
      (List.mem_append_left _ (List.mem_append_left _ hb)) a (below_sub (by omega_using []) (Nat.lt_of_le_of_lt hroom s.sp.isLt) a hc) ha).symm

/-- `kept_of_out`, if it does not read the `W` bytes below the stack pointer
(`RTaintF.ScrubOk`), which the record is in. -/
theorem FrameAbi.kept_of_scrub (hA : FrameAbi A) (hk : (sig.words A.ptrBits).length ≤ 8) {W : Nat}
    (hW : 16 ≤ W) (h : RTaintF.ScrubOk (sig.contract A pre post wa stack leak) W) :
    PostKept (sig.contract A pre post wa stack leak) (sig.contract A pre post wa (stack + 16) leak) := by
  intro s u m hs hq hm
  have hs' := hA.preMono hk (Nat.le_add_right stack 16) hs
  have hsp := h.sp s hs'
  have hq' : (sig.contract A pre post wa stack leak).post s u := by
    simp only [Sig.contract] at hs' hq ⊢
    cases e : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) with
    | none => rw [e] at hs'; exact hs'.elim
    | some f =>
      simp only [e] at hq ⊢
      simpa only [hA.args _ f (by rwa [List.length_map]) e, hA.mem, inner_mem] using hq
  refine h.post s u (framedEnd s u m) hs' hq' (fun a ha => hm a fun hc => ha ?_) rfl
  have := below_sub hW (Nat.lt_of_le_of_lt hsp s.sp.isLt) a hc
  simp only [Region.Contains] at this
  exact Nat.lt_of_succ_le this

/-- What a cleanup's proof says of the postcondition, without its result. -/
theorem Scrub.ScrubAllOk.scrubOk {k : Contract isa} {W rb : Nat} (h : Scrub.ScrubAllOk k W rb) : RTaintF.ScrubOk k W :=
  ⟨h.sp, fun s u u' hs hq hm hx => h.post s u u' hs hq hm (by rw [hx]), h.pub⟩

/-! ## A framed function is verified -/

theorem Outside.inner {s₁ s₂ : State} (h : Outside 0 s₁ s₂) : Outside 0 (inner s₁) (inner s₂) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  refine ⟨h₁, h₂, fun r hr => ?_, h₄, ?_, h₆⟩
  · simp only [VG.AArch64.inner]
    rw [h₅, h₃ r hr]
  · simp only [VG.AArch64.inner]; rw [h₅]

/-! ### Code with a cleanup calls nothing indirectly if the code before it does not -/

section
open VG.AArch64.Scrub VG.Impl.Scrub.AArch64

theorem noIcall_of_inames : ∀ {c : Prog isa}, inames c = [] → noIcall c = true
  | .block _, _ => rfl
  | .seq a b, h => by
    simp only [inames, List.append_eq_nil_iff] at h
    simp only [noIcall, noIcall_of_inames h.1, noIcall_of_inames h.2, Bool.and_self]
  | .ite _ a b, h => by
    simp only [inames, List.append_eq_nil_iff] at h
    simp only [noIcall, noIcall_of_inames h.1, noIcall_of_inames h.2, Bool.and_self]
  | .loop b _, h => noIcall_of_inames (c := b) h
  | .call _ b, h => noIcall_of_inames (c := b) h
  | .frame _ b _, h => noIcall_of_inames (c := b) h
  | .icall .., h => by simp only [inames] at h; cases h

/-- What the cleanup's proof evaluates of code that takes no tables of
functions says that it calls nothing indirectly. -/
theorem noIcall_of_scrubSide {c : Prog isa} {W rb : Nat} {cl : Clear} (h : scrubSide c W rb cl [] = true)
    (hW : W ≠ 0 := by decide) : noIcall c = true := by
  refine noIcall_of_inames (List.eq_nil_iff_forall_not_mem.mpr fun n hn => ?_)
  simp only [scrubSide, hW, ite_false, Bool.and_eq_true] at h
  have := List.all_eq_true.mp h.1.1.1.1.2 n hn
  simp only [tableFns, List.flatMap_nil, List.not_mem_nil, decide_false, Bool.false_eq_true] at this

theorem noIcall_withRet {rb : Nat} {c : Prog isa} (h : noIcall c = true) : noIcall (withRet rb c) = true := by
  simp only [withRet, noIcall, h, Bool.and_self]

theorem noIcall_scrubTail (W : Nat) : noIcall (scrubTail W) = true := by
  unfold scrubTail
  split <;> rfl

theorem noIcall_clearCode (b : Bool) (cl : Clear) : noIcall (clearCode b cl) = true := by
  cases b
  · rfl
  · by_cases h : allHis cl.his = true
    · simp only [clearCode, ite_true, clearsCall, h]; rfl
    · simp only [clearCode, ite_true, clearsCall, h]; rfl

theorem noIcall_scrubAll {W rb : Nat} {cl : Clear} {c : Prog isa} (h : noIcall c = true) :
    noIcall (scrubAll W rb cl c) = true := by
  have h' : noIcall (withRet rb (.seq c (.block (clearsOf cl)))) = true :=
    noIcall_withRet (by simp only [noIcall, h, Bool.and_self])
  unfold scrubAll
  split
  · exact h'
  · rw [noIcall, h', noIcall_scrubTail, Bool.and_self]

theorem noIcall_scrubAllC {W rb : Nat} {cl : Clear} {c : Prog isa} (h : noIcall c = true) :
    noIcall (scrubAllC W rb cl c) = true := by
  have h' : noIcall (withRet rb (.seq c (clearCode true cl))) = true :=
    noIcall_withRet (by simp only [noIcall, h, noIcall_clearCode, Bool.and_self])
  unfold scrubAllC
  split
  · exact h'
  · rw [noIcall, h', noIcall_scrubTail, Bool.and_self]

theorem noIcall_scrubAllL {W rb : Nat} {cl : Clear} {c : Prog isa} (h : noIcall c = true) :
    noIcall (scrubAllL W rb cl c) = true := by
  rw [scrubAllL, noIcall, noIcall_withRet (by simp only [noIcall, h, Bool.and_self])]; rfl

theorem noIcall_scrubAllLC {W rb : Nat} {cl : Clear} {c : Prog isa} (h : noIcall c = true) :
    noIcall (scrubAllLC W rb cl c) = true := by
  rw [scrubAllLC, noIcall, noIcall_withRet (by simp only [noIcall, h, noIcall_clearCode, Bool.and_self])]; rfl

/-! ### The functions the code with its cleanup calls indirectly -/

theorem inames_withRet {rb : Nat} {c : Prog isa} : inames (withRet rb c) = inames c := by
  simp only [withRet, inames, List.append_nil]

theorem inames_scrubAll {W rb : Nat} {cl : Clear} {c : Prog isa} : inames (scrubAll W rb cl c) = inames c := by
  unfold scrubAll
  split <;> simp only [inames, inames_withRet, inames_of_noIcall (noIcall_scrubTail W), List.append_nil]

theorem inames_scrubAllC {W rb : Nat} {cl : Clear} {c : Prog isa} : inames (scrubAllC W rb cl c) = inames c := by
  unfold scrubAllC
  split <;> simp only [inames, inames_withRet, inames_of_noIcall (noIcall_clearCode true cl),
    inames_of_noIcall (noIcall_scrubTail W), List.append_nil]

/-- The cleanup calls nothing indirectly. -/
theorem tablesCall_scrubAll {W rb : Nat} {cl : Clear} {c : Prog isa} {ts : List (String × List FnTable)}
    (h : tablesCall c ts = true) : tablesCall (scrubAll W rb cl c) ts = true := by
  rwa [tablesCall, inames_scrubAll]

theorem tablesCall_scrubAllC {W rb : Nat} {cl : Clear} {c : Prog isa} {ts : List (String × List FnTable)}
    (h : tablesCall c ts = true) : tablesCall (scrubAllC W rb cl c) ts = true := by
  rwa [tablesCall, inames_scrubAllC]

end

/-- Code verified for a function, whose arguments are all in registers and
whose postcondition does not read the frame record's bytes, is verified in a
frame that holds its frame record, with 16 more bytes of stack:
it meets its contract in constant time, returns without secret residue, and
uses the frame pointer so that a profiler can follow it. -/
theorem framed_keptS {c : Prog isa} {rb : Nat} (hA : FrameAbi A)
    (h : VerifiedScrubbed target c (sig.contract A pre post wa stack leak) rb)
    (hc : ∀ s₁ s₂, A.pub s₁ s₂ → ∀ n ∈ inames c, s₁.syms n = s₂.syms n)
    (hk : (sig.words A.ptrBits).length ≤ 8)
    (hpost : PostKept (sig.contract A pre post wa stack leak) (sig.contract A pre post wa (stack + 16) leak))
    (hsat : ∃ s, (sig.contract A pre post wa (stack + 16) leak).pre s) :
    VerifiedScrubbed target (framed c) (sig.contract A pre post wa (stack + 16) leak) rb := by
  obtain ⟨⟨hcor, hct, -⟩, hres, -, hfp⟩ := h
  have hrun : ∀ s, (sig.contract A pre post wa (stack + 16) leak).pre s → ∃ t u m,
      Exec isa c (inner s) t u ∧ abiPreserved (inner s) u ∧
      (sig.contract A pre post wa stack leak).post (inner s) u ∧
      Exec isa (framed c) s
        ((addrs (.pushPair .x29 .x30 16) s).map .addr ++ t ++ (addrs (.popPair .x29 .x30 16) u).map .addr)
        (framedEnd s u m) ∧
      ∀ x, m x = if (record s).Contains x 1 then
        lose (withRecord s) (s.sp - BitVec.ofNat 64 16) 16 u.unknowns x else u.mem x := by
    intro s hs
    obtain ⟨h₁, h₂, h₃⟩ := hA.contractPre hk hs
    obtain ⟨t, u, he, ha, hq⟩ := hcor _ h₃
    obtain ⟨m, hm⟩ := framed_run h₁ h₂ he
    exact ⟨t, u, m, he, ha, hq, hm⟩
  refine ⟨⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, hsat⟩,
    fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp ho hu e₁ e₂ => ?_, (fun ty _ h => by cases ty <;> cases h), ⟨?_, ?_⟩⟩
  · obtain ⟨t, u, m, -, ha, hq, e, hm⟩ := hrun s hs
    refine ⟨_, _, e, ⟨fun r hr => ?_, rfl, ha.2.2⟩, hpost s u m hs hq fun x hx => ?_⟩
    · have h29 : r ≠ .x29 := by rintro rfl; exact absurd hr (by decide)
      by_cases h30 : r = .x30
      · subst h30; rfl
      · have := ha.1 r hr
        simp only [inner, h29, ite_false] at this
        simp only [framedEnd, h29, h30, ite_false]; exact this
    · rw [hm, ite_eq_right hx]
  · obtain ⟨u₁, v₁, m₁, f₁, a₁, -, x₁, -⟩ := hrun s₁ h₁
    obtain ⟨u₂, v₂, m₂, f₂, a₂, -, x₂, -⟩ := hrun s₂ h₂
    obtain ⟨hsp, hp'⟩ := hA.contractPub hk hp
    have hv : v₁.sp = v₂.sp := by
      rw [a₁.2.1, a₂.2.1]; show _ - _ = _ - _; rw [hsp]
    rw [(Exec.det e₁ x₁).1, (Exec.det e₂ x₂).1,
      hct _ _ _ _ _ _ (hA.contractPre hk h₁).2.2 (hA.contractPre hk h₂).2.2 hp' f₁ f₂]
    simp only [addrs, hsp, hv]
  · obtain ⟨u₁, v₁, m₁, f₁, -, -, x₁, w₁⟩ := hrun s₁ h₁
    obtain ⟨u₂, v₂, m₂, f₂, -, -, x₂, w₂⟩ := hrun s₂ h₂
    obtain ⟨hsp, hp'⟩ := hA.contractPub hk hp
    have p₁ := (hA.contractPre hk h₁).2.2
    have p₂ := (hA.contractPre hk h₂).2.2
    obtain rfl := hct _ _ _ _ _ _ p₁ p₂ hp' f₁ f₂
    have hun := (Exec.unknowns_agreeS f₁ [] [] f₂ (hc s₁ s₂ (contract_pub hp)) (by show _ - _ = _ - _; rw [hsp]) hu rfl).2
    obtain ⟨r₁, r₂, r₃, r₄, -, r₆, r₇, r₈, r₉, r₁₀, r₁₁, r₁₂⟩ := hres _ _ _ _ _ _ p₁ p₂ hp' ho.inner hu f₁ f₂
    rw [(Exec.det e₁ x₁).2, (Exec.det e₂ x₂).2]
    refine ⟨ho.1, ho.2.1, fun r hr => ?_, r₄, hsp, r₆, r₇, r₈, r₉, r₁₀, r₁₁, fun x hx => ?_⟩
    · simp only [framedEnd]
      rw [ho.2.2.1 .x30 (by decide), ho.2.2.1 .x29 (by decide), r₃ r hr]
    · show m₁ x = m₂ x
      have hrec : withRecord s₁ x = withRecord s₂ x ∨ ¬ (record s₁).Contains x 1 := by
        by_cases hx' : (record s₁).Contains x 1
        · refine .inl ?_
          have hx₁ : ∀ r ∈ s₁.rd ++ s₁.wr, ¬ r.Contains x 1 := hx
          simp only [withRecord, Mem.write]
          rw [ho.2.2.1 .x30 (by decide), ho.2.2.1 .x29 (by decide), hsp, ho.2.2.2.2.2.2.2.2.2.2.2 x hx₁]
        · exact .inr hx'
      rw [w₁, w₂, show record s₂ = record s₁ by simp only [record, hsp]]
      by_cases hx' : (record s₁).Contains x 1
      · rcases hrec with hrec | hrec
        · simp only [hx', ite_true, lose]; rw [hrec, hun, hsp]
        · exact absurd hx' hrec
      · simp only [hx', ite_false]
        refine r₁₂ x fun r hr => hx r ?_
        rw [(Exec.rdwr f₁).1, (Exec.rdwr f₁).2.1] at hr; exact hr
  · exact ⟨rfl, rfl, fun h => (Bool.noConfusion h), ⟨rfl, fun _ h => by cases h⟩, hfp.sets⟩
  · intro s t s' hs e
    obtain ⟨u, v, m, -, -, -, x, -⟩ := hrun s hs
    rw [(Exec.det e x).2]; rfl

/-- Runs that agree on what is public agree on the addresses of the functions
that code without indirect calls calls indirectly: none. -/
theorem syms_of_noIcall {c : Prog isa} (hc : noIcall c = true) (s₁ s₂ : State) (_ : A.pub s₁ s₂) :
    ∀ n ∈ inames c, s₁.syms n = s₂.syms n := by
  rw [inames_of_noIcall hc]; intro _ h; cases h

/-- `framed_keptS` for code that calls nothing indirectly. -/
theorem framed_kept {c : Prog isa} {rb : Nat} (hA : FrameAbi A)
    (h : VerifiedScrubbed target c (sig.contract A pre post wa stack leak) rb)
    (hc : noIcall c = true) (hk : (sig.words A.ptrBits).length ≤ 8)
    (hpost : PostKept (sig.contract A pre post wa stack leak) (sig.contract A pre post wa (stack + 16) leak))
    (hsat : ∃ s, (sig.contract A pre post wa (stack + 16) leak).pre s) :
    VerifiedScrubbed target (framed c) (sig.contract A pre post wa (stack + 16) leak) rb :=
  framed_keptS hA h (syms_of_noIcall hc) hk hpost hsat

/-- `framed_kept` for a postcondition that reads the memory on return only
within the function's buffers. -/
theorem framed_scrubbed {c : Prog isa} {rb : Nat} (hA : FrameAbi A)
    (h : VerifiedScrubbed target c (sig.contract A pre post wa stack leak) rb)
    (hc : noIcall c = true) (hk : (sig.words A.ptrBits).length ≤ 8) (hpost : PostOut A sig pre post)
    (hsat : ∃ s, (sig.contract A pre post wa (stack + 16) leak).pre s) :
    VerifiedScrubbed target (framed c) (sig.contract A pre post wa (stack + 16) leak) rb :=
  framed_kept hA h hc hk (hA.kept_of_out hk hpost) hsat

/-- `framed_kept` for a function that zeroes its own stack, of which its
cleanup's proof says that its postcondition does not read it (`ScrubOk`). -/
theorem framed_sel {c : Prog isa} {rb W : Nat} (hA : FrameAbi A)
    (h : VerifiedScrubbed target c (sig.contract A pre post wa stack leak) rb)
    (hc : noIcall c = true) (hk : (sig.words A.ptrBits).length ≤ 8) (hW : 16 ≤ W)
    (hok : RTaintF.ScrubOk (sig.contract A pre post wa stack leak) W)
    (hsat : ∃ s, (sig.contract A pre post wa (stack + 16) leak).pre s) :
    VerifiedScrubbed target (framed c) (sig.contract A pre post wa (stack + 16) leak) rb :=
  framed_kept hA h hc hk (hA.kept_of_scrub hk hW hok) hsat

/-- `framed_sel` for a function whose cleanup's proof is `ScrubAllOk`. -/
theorem framed_ok {c : Prog isa} {rb W : Nat} (hA : FrameAbi A)
    (h : VerifiedScrubbed target c (sig.contract A pre post wa stack leak) rb)
    (hc : noIcall c = true) (hk : (sig.words A.ptrBits).length ≤ 8) (hW : 16 ≤ W)
    (hok : Scrub.ScrubAllOk (sig.contract A pre post wa stack leak) W rb)
    (hsat : ∃ s, (sig.contract A pre post wa (stack + 16) leak).pre s) :
    VerifiedScrubbed target (framed c) (sig.contract A pre post wa (stack + 16) leak) rb :=
  framed_sel hA h hc hk hW hok.scrubOk hsat

/-- `framed_ok` for a function that calls the functions of the tables `ts` it
takes, and no others indirectly. -/
theorem framed_okT {c : Prog isa} {rb W : Nat} {ts : List (String × List FnTable)}
    {pre : Curry (sig.words (A.withTables sig ts).ptrBits) (Mem → Prop)} {post : sig.Post (A.withTables sig ts).ptrBits}
    {leak : Option (Curry (sig.words (A.withTables sig ts).ptrBits) (Mem → List Nat))}
    (hA : FrameAbi (A.withTables sig ts))
    (h : VerifiedScrubbed target c (sig.contract (A.withTables sig ts) pre post wa stack leak) rb)
    (hc : tablesCall c ts = true) (hk : (sig.words (A.withTables sig ts).ptrBits).length ≤ 8) (hW : 16 ≤ W)
    (hok : Scrub.ScrubAllOk (sig.contract (A.withTables sig ts) pre post wa stack leak) W rb)
    (hsat : ∃ s, (sig.contract (A.withTables sig ts) pre post wa (stack + 16) leak).pre s) :
    VerifiedScrubbed target (framed c) (sig.contract (A.withTables sig ts) pre post wa (stack + 16) leak) rb :=
  framed_keptS hA h (fun _ _ hp n hn => tables_pub_syms hp n (of_decide_eq_true (List.all_eq_true.mp hc n hn))) hk
    (hA.kept_of_scrub hk hW hok.scrubOk) hsat

/-- `verifiedScrubbedOfC` of a function in its frame: from what the cleanup's
proof needs of the code, and a state that meets the contract with the
frame record's 16 bytes. -/
theorem framedOfC {c : Prog isa} {rb W : Nat} (hA : FrameAbi A)
    (hv : Verified target c (sig.contract A pre post wa stack leak))
    (hok : Scrub.ScrubAllOk (sig.contract A pre post wa stack leak) W rb)
    (hW : 0 < W ∧ W < 4096 ∧ W % 16 = 0) (hd : 16 * c.aarch64Depth ≤ W)
    (hs : sideAll (fun i => !i.writesDit) c = true) (hrb : rb = 0 ∨ rb = 32 ∨ rb = 64)
    (hk : (sig.words A.ptrBits).length ≤ 8) (hsat : ∃ s, (sig.contract A pre post wa (stack + 16) leak).pre s) :
    VerifiedScrubbed target (framed (VG.Impl.Scrub.AArch64.scrubAllC W rb (VG.Impl.Scrub.AArch64.Clear.of c) c)) (sig.contract A pre post wa (stack + 16) leak) rb :=
  framed_ok hA (verifiedScrubbedOfC hv hok hW hd hs hrb) (noIcall_scrubAllC (noIcall_of_sideAll hs)) hk
    (by omega_using [hW]) hok hsat

/-- `verifiedScrubbedOf` of a function in its frame: from what the cleanup's
proof needs of the code, and a state that meets the contract with the
frame record's 16 bytes. -/
theorem framedOf {c : Prog isa} {rb W : Nat} (hA : FrameAbi A)
    (hv : Verified target c (sig.contract A pre post wa stack leak))
    (hok : Scrub.ScrubAllOk (sig.contract A pre post wa stack leak) W rb)
    (hW : 0 < W ∧ W < 4096 ∧ W % 16 = 0) (hd : 16 * c.aarch64Depth ≤ W)
    (hs : sideAll (fun i => !i.writesDit) c = true) (hrb : rb = 0 ∨ rb = 32 ∨ rb = 64)
    (hk : (sig.words A.ptrBits).length ≤ 8) (hsat : ∃ s, (sig.contract A pre post wa (stack + 16) leak).pre s) :
    VerifiedScrubbed target (framed (VG.Impl.Scrub.AArch64.scrubAll W rb (VG.Impl.Scrub.AArch64.Clear.of c) c)) (sig.contract A pre post wa (stack + 16) leak) rb :=
  framed_ok hA (verifiedScrubbedOf hv hok hW hd hs hrb) (noIcall_scrubAll (noIcall_of_sideAll hs)) hk
    (by omega_using [hW]) hok hsat

/-- `verifiedScrubbedAll` of a function in its frame, for code that calls
nothing indirectly: from the code's proof, what its cleanup needs of its
postcondition and of its instructions, and a state that meets the contract
with the frame record's 16 bytes. -/
theorem framedAll {c : Prog isa} {rb W : Nat} {cl : VG.Impl.Scrub.AArch64.Clear} (hA : FrameAbi A)
    (hv : Verified target c (sig.contract A pre post wa stack leak))
    (hok : Scrub.ScrubAllOk (sig.contract A pre post wa stack leak) W rb)
    (hs : scrubSide c W rb cl [] = true) (hsat : ∃ s, (sig.contract A pre post wa (stack + 16) leak).pre s)
    (hW : 0 < W := by decide) (hk : (sig.words A.ptrBits).length ≤ 8 := by decide) :
    VerifiedScrubbed target (framed (VG.Impl.Scrub.AArch64.scrubAll W rb cl c))
      (sig.contract A pre post wa (stack + 16) leak) rb := by
  obtain ⟨hwf, hkp, hdit, hrb⟩ := keeps_of_side hs
  have hs' := hs
  simp only [scrubSide, Nat.pos_iff_ne_zero.mp hW, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs'
  have hW' : 0 < W ∧ W < 4096 ∧ W % 16 = 0 := ⟨hW, hs'.1.1.1.1.1.1.1, hs'.1.1.1.1.1.1.2⟩
  have hn := noIcall_of_scrubSide hs (Nat.pos_iff_ne_zero.mp hW)
  exact framed_ok hA ⟨Verified.scrubAllOfV hv hok hs,
      noResidue_scrubAll hwf hkp hv hW' hok.room hs'.1.1.1.1.1.2 hdit
        (fun _ _ _ n h => by rw [inames_of_noIcall hn] at h; cases h) hrb,
      (fun ty _ h => by cases ty <;> cases h), fpSafe_scrubAll hwf hdit hok.room hs'.1.1.1.1.1.2⟩
    (noIcall_scrubAll hn) hk (by omega_using [hW']) hok hsat

/-- `framedAll` for a function whose cleanup is `scrubAllC`'s. -/
theorem framedAllC {c : Prog isa} {rb W : Nat} {cl : VG.Impl.Scrub.AArch64.Clear} (hA : FrameAbi A)
    (hv : Verified target c (sig.contract A pre post wa stack leak))
    (hok : Scrub.ScrubAllOk (sig.contract A pre post wa stack leak) W rb)
    (hs : scrubSide c W rb cl [] = true) (hsat : ∃ s, (sig.contract A pre post wa (stack + 16) leak).pre s)
    (hW : 0 < W := by decide) (hk : (sig.words A.ptrBits).length ≤ 8 := by decide) :
    VerifiedScrubbed target (framed (VG.Impl.Scrub.AArch64.scrubAllC W rb cl c))
      (sig.contract A pre post wa (stack + 16) leak) rb := by
  obtain ⟨hwf, hkp, hdit, hrb⟩ := keeps_of_side hs
  have hs' := hs
  simp only [scrubSide, Nat.pos_iff_ne_zero.mp hW, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs'
  have hW' : 0 < W ∧ W < 4096 ∧ W % 16 = 0 := ⟨hW, hs'.1.1.1.1.1.1.1, hs'.1.1.1.1.1.1.2⟩
  have hn := noIcall_of_scrubSide hs (Nat.pos_iff_ne_zero.mp hW)
  exact framed_ok hA ⟨Verified.scrubAllCOfV hv hok hs,
      noResidue_scrubAllC hwf hkp hv hW' hok.room hs'.1.1.1.1.1.2 hdit
        (fun _ _ _ n h => by rw [inames_of_noIcall hn] at h; cases h) hrb,
      (fun ty _ h => by cases ty <;> cases h), fpSafe_scrubAllC hdit hok.room hs'.1.1.1.1.1.2⟩
    (noIcall_scrubAllC hn) hk (by omega_using [hW']) hok hsat

/-- The stack a cleanup wipes is less than 4096 bytes. -/
theorem lt_of_scrubSide {c : Prog isa} {W rb : Nat} {cl : VG.Impl.Scrub.AArch64.Clear} {ts : List (String × List FnTable)}
    (hs : scrubSide c W rb cl ts = true) : W < 4096 := by
  by_cases hW : W = 0
  · omega_using [hW]
  · simp only [scrubSide, hW, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hs
    exact hs.1.1.1.1.1.1.1

/-! ## Satisfiability with more stack -/

/-- A contract some state satisfies is satisfied with less stack. -/
theorem FrameAbi.stackMono (hA : FrameAbi A) (hk : (sig.words A.ptrBits).length ≤ 8) {n N : Nat} (hn : n ≤ N)
    (h : ∃ s, (sig.contract A pre post wa N leak).pre s) : ∃ s, (sig.contract A pre post wa n leak).pre s :=
  h.elim fun s hs => ⟨s, hA.preMono hk hn hs⟩

end

/-- `satArg` with the values `ints` for the integers. -/
def satArgOf (sig : Sig) (ints : List Nat) (i : Nat) : BitVec 64 :=
  match (sig.words abi.ptrBits)[i]? with
  | some .addr => BitVec.ofNat 64 (2 ^ 40 * (i + 1))
  | _ => BitVec.ofNat 64 (ints.getD i 0)

/-- `satRegs` with the values `ints` for the integers (an entry for each
argument word, that of a pointer unused). -/
def satRegsOf (sig : Sig) (ints : List Nat) : State :=
  let g : Reg → BitVec 64 := fun r => match r with
    | .x0 => satArgOf sig ints 0 | .x1 => satArgOf sig ints 1 | .x2 => satArgOf sig ints 2
    | .x3 => satArgOf sig ints 3 | .x4 => satArgOf sig ints 4 | .x5 => satArgOf sig ints 5
    | .x6 => satArgOf sig ints 6 | .x7 => satArgOf sig ints 7 | _ => 0
  let vs := (argRegs.take (sig.words abi.ptrBits).length).map g
  let bufs := Sig.bufs sig.params vs
  { gpr := g, sp := BitVec.ofNat 64 (2 ^ 63), mem := fun _ => 0,
    rd := (bufs.filter (!·.2)).map (·.1) ++ Sig.lists abi.ptrBits (fun _ => 0) sig.params vs, wr := (bufs.filter (·.2)).map (·.1) }

/-- A contract whose arguments are all in registers is satisfiable with any
stack up to a megabyte if `satRegsOf` satisfies what `Sig.check` evaluates
and its further precondition. -/
theorem sat_regsOf (ints : List Nat) {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
    (hk : (sig.words abi.ptrBits).length ≤ 8) (hs : stack ≤ 2 ^ 20)
    (hc : Sig.check abi sig wa (2 ^ 20) (satRegsOf sig ints) = true)
    (hp : Curry.apply (sig.words abi.ptrBits) pre (regArgs sig (satRegsOf sig ints)) (fun _ => 0)) :
    ∃ s, (sig.contract abi pre post wa stack leak).pre s := by
  refine FrameAbi.abi.stackMono hk hs ?_
  have hk' : (sig.words 64).length ≤ argRegs.length := hk
  refine ⟨satRegsOf sig ints, Sig.contract_pre_of_check hc ?_⟩
  simp only [Sig.wfPre, abi, List.length_map, hk', ite_true]
  exact ⟨by show (2 ^ 20 : Nat) ≤ (BitVec.ofNat 64 (2 ^ 63)).toNat; decide, hp⟩

/-- `satRegsOf` of a signature with more arguments than registers: the others
are on the stack, and the memory is `m` elsewhere. -/
def satArgsOf (sig : Sig) (ints : List Nat) (m : Mem := fun _ => 0) : State :=
  let s := satRegsOf sig ints
  let n := (sig.words abi.ptrBits).length
  let vs := (List.range n).map (satArgOf sig ints)
  let bufs := Sig.bufs sig.params vs
  { s with
    mem := fun a =>
      let d := (a - s.sp).toNat
      if d < 8 * (n - 8) then (satArgOf sig ints (8 + d / 8)).extractLsb' (8 * (d % 8)) 8 else m a
    rd := (bufs.filter (!·.2)).map (·.1) ++ Sig.lists abi.ptrBits m sig.params vs ++ [⟨s.sp, 8 * (n - 8)⟩]
    wr := (bufs.filter (·.2)).map (·.1) }

/-- A contract with arguments on the stack is satisfiable if `satArgsOf`
satisfies what `Sig.check` evaluates and its further precondition. -/
theorem sat_argsOf (ints : List Nat) {m : Mem} {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
    (hs : stack ≤ 2 ^ 20) (hw : (sig.words abi.ptrBits).length ≤ 2 ^ 20)
    (hc : Sig.check abi sig wa (2 ^ 20) (satArgsOf sig ints m) = true)
    (hp : match abi.args ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)) with
      | none => False
      | some vals => Curry.apply (sig.words abi.ptrBits) pre (vals (satArgsOf sig ints m)) (satArgsOf sig ints m).mem) :
    ∃ s, (sig.contract abi pre post wa stack leak).pre s := by
  refine ⟨_, abi_preMono hs (Sig.contract_pre_of_check hc ?_)⟩
  revert hp
  dsimp only [Sig.wfPre]
  cases abi.args ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)) with
  | none => exact fun h => h
  | some vals =>
    refine fun hp => ⟨?_, hp⟩
    have hsp : (satArgsOf sig ints m).sp.toNat = 2 ^ 63 := by show (BitVec.ofNat 64 (2 ^ 63)).toNat = _; decide
    have hn : ∀ n, n ≤ 2 ^ 20 → (match n with | 0 => True | n => n ≤ (satArgsOf sig ints m).sp.toNat) := by
      intro n h
      split
      · trivial
      · rw [hsp]; omega_using [h]
    simp only [abi, List.length_map] at hw ⊢
    split
    · exact hn _ (Nat.le_refl _)
    · refine ⟨hn _ (Nat.le_refl _), ?_⟩
      rw [hsp]; omega_using [hw]

/-! ### With tables of constants -/

/-- The address of table `i` in `tablesMem`. -/
def tableAt (i : Nat) : Addr := BitVec.ofNat 64 (2 ^ 50 + 2 ^ 30 * i)

/-- A memory that holds the tables `cs`, from number `i`, each at its
`tableAt`, and zeros elsewhere. -/
def tablesMem : Nat → List (String × List (BitVec 64)) → Mem
  | _, [] => fun _ => 0
  | i, c :: cs => fun a => if (a - tableAt i).toNat < 8 * c.2.length then constMem (tableAt i) c.2 a
    else tablesMem (i + 1) cs a

/-- The addresses `tablesMem` has the tables at. -/
def tablesSym : Nat → List (String × List (BitVec 64)) → String → BitVec 64
  | _, [] => fun _ => 0
  | i, c :: cs => fun n => if n = c.1 then tableAt i else tablesSym (i + 1) cs n

/-- What `sat_constsOf` needs of the tables, which it evaluates. -/
def tablesOk (cs : List (String × List (BitVec 64))) : Bool :=
  decide (cs.map (·.1)).Nodup && cs.all (fun c => decide (c.2.length < 2 ^ 26)) && decide (cs.length < 2 ^ 10)

theorem tableAt_toNat {i : Nat} (h : i < 2 ^ 10) : (tableAt i).toNat = 2 ^ 50 + 2 ^ 30 * i := by
  rw [tableAt, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega_using [h])

/-- A table's address: one of those from `i` on. -/
theorem tablesSym_eq : ∀ (i : Nat) (cs : List (String × List (BitVec 64))) (c), c ∈ cs →
    ∃ j, i ≤ j ∧ j < i + cs.length ∧ tablesSym i cs c.1 = tableAt j
  | i, d :: cs, c, hc => by
    by_cases h : c.1 = d.1
    · exact ⟨i, Nat.le_refl _, by simp, by simp [tablesSym, h]⟩
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact absurd rfl h
      · obtain ⟨j, h₁, h₂, h₃⟩ := tablesSym_eq (i + 1) cs c hc
        exact ⟨j, by omega_using [h₁], by rw [List.length_cons]; omega_using [h₂], by simp only [tablesSym, h, ite_false, h₃]⟩

theorem tablesMem_held : ∀ (i : Nat) (cs : List (String × List (BitVec 64))), i + cs.length < 2 ^ 10 →
    (∀ c ∈ cs, c.2.length < 2 ^ 26) → (cs.map (·.1)).Nodup →
    Abi.constsHeld (tablesMem i cs) (tablesSym i cs) cs
  | i, [], _, _, _ => fun _ h => by cases h
  | i, d :: cs, hi, hl, hn => by
    rw [List.length_cons] at hi
    have hd := hl d (List.mem_cons_self ..)
    have hai := tableAt_toNat (i := i) (by omega_using [hi])
    rw [List.map_cons, List.nodup_cons] at hn
    intro c hc k hk
    rcases List.mem_cons.mp hc with rfl | hc'
    · rw [show tablesSym i (c :: cs) c.1 = tableAt i by simp [tablesSym]]
      rw [← constMem_held (tableAt i) c.2 (by omega_using [hd]) k hk]
      refine congrArg (BitVec.setWidth 64) (Mem.read_congr fun j hj => ?_)
      simp only [tablesMem]
      refine ite_eq_left ?_
      bv_omega
    · have hne : c.1 ≠ d.1 := fun h => hn.1 (h ▸ List.mem_map_of_mem hc')
      have hs : tablesSym i (d :: cs) c.1 = tablesSym (i + 1) cs c.1 := by simp only [tablesSym, hne, ite_false]
      rw [hs, ← tablesMem_held (i + 1) cs (by omega_using [hi]) (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hn.2 c hc' k hk]
      obtain ⟨j, h₁, h₂, h₃⟩ := tablesSym_eq (i + 1) cs c hc'
      have haj := tableAt_toNat (i := j) (by omega_using [h₂, hi])
      have hc₂ := hl c (List.mem_cons_of_mem _ hc')
      refine congrArg (BitVec.setWidth 64) (Mem.read_congr fun x hx => ?_)
      simp only [tablesMem]
      refine ite_eq_right ?_
      rw [h₃]
      have hge : 2 ^ 30 * (i + 1) ≤ 2 ^ 30 * j := Nat.mul_le_mul_left _ h₁
      generalize 2 ^ 30 * j = J at haj hge
      rw [Nat.mul_add] at hge
      generalize 2 ^ 30 * i = I at hai hge
      bv_omega

/-- `satRegsOf` with a memory that holds the tables `cs`, which it may not
read. -/
def satTablesOf (sig : Sig) (ints : List Nat) (cs : List (String × List (BitVec 64))) : State :=
  { satRegsOf sig ints with syms := tablesSym 0 cs, mem := tablesMem 0 cs }

/-- `sat_regsOf` of a contract with tables of constants. -/
theorem sat_constsOf (ints : List Nat) {sig : Sig} {c₀ : String × List (BitVec 64)}
    {cs : List (String × List (BitVec 64))} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
    (hk : (sig.words abi.ptrBits).length ≤ 8) (hs : stack ≤ 2 ^ 20)
    (hc : Sig.check abi sig wa (2 ^ 20) (satTablesOf sig ints (c₀ :: cs)) = true)
    (hb : (satRegsOf sig ints).wr.all (fun r => decide (r.base.toNat + r.len ≤ 2 ^ 50)) = true)
    (ht : tablesOk (c₀ :: cs) = true)
    (hp : Curry.apply (sig.words abi.ptrBits) pre (regArgs sig (satRegsOf sig ints)) (tablesMem 0 (c₀ :: cs))) :
    ∃ s, (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa stack leak).pre s := by
  refine (FrameAbi.abi.withConsts (c₀ :: cs)).stackMono hk hs ?_
  have hk' : (sig.words 64).length ≤ argRegs.length := hk
  have hbase : (sig.contract abi pre post wa (2 ^ 20) leak).pre (satTablesOf sig ints (c₀ :: cs)) := by
    refine Sig.contract_pre_of_check hc ?_
    simp only [Sig.wfPre, abi, List.length_map, hk', ite_true]
    exact ⟨by show (2 ^ 20 : Nat) ≤ (BitVec.ofNat 64 (2 ^ 63)).toNat; decide, hp⟩
  simp only [tablesOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ht hb
  obtain ⟨⟨hn, hlen⟩, hcs⟩ := ht
  have hrL : (Abi.constRegions (tablesSym 0 (c₀ :: cs)) (c₀ :: cs)).length = (c₀ :: cs).length := by simp [Abi.constRegions]
  refine ⟨(satTablesOf sig ints (c₀ :: cs)).withRegions
    ((satRegsOf sig ints).rd ++ Abi.constRegions (tablesSym 0 (c₀ :: cs)) (c₀ :: cs)) (satRegsOf sig ints).wr,
    pre_consts.mpr ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · have e : stripConsts (c₀ :: cs) ((satTablesOf sig ints (c₀ :: cs)).withRegions
        ((satRegsOf sig ints).rd ++ Abi.constRegions (tablesSym 0 (c₀ :: cs)) (c₀ :: cs)) (satRegsOf sig ints).wr) =
        satTablesOf sig ints (c₀ :: cs) := by
      simp only [stripConsts, State.withRegions, List.length_append, hrL, Nat.add_sub_cancel, List.take_left']
      rfl
    rw [e]; exact hbase
  · simp only [State.withRegions, List.length_append, hrL, Nat.add_sub_cancel, List.drop_left']
    rfl
  · exact tablesMem_held 0 _ (by omega_using [hcs]) hlen hn
  · intro t ht
    obtain ⟨c, hc', rfl⟩ := List.mem_map.mp ht
    obtain ⟨j, -, h₂, h₃⟩ := tablesSym_eq 0 _ c hc'
    have ha := tableAt_toNat (i := j) (by omega_using [h₂, hcs])
    have hl := hlen c hc'
    have hj : j < 2 ^ 10 := by omega_using [h₂, hcs]
    change (tablesSym 0 (c₀ :: cs) c.1).toNat + _ ≤ _ ∧ _
    simp only [satTablesOf, State.withRegions, h₃]
    refine ⟨by show _ ≤ 2 ^ 64; omega_using [ha, hl, hj], fun r hr x hx hx' => ?_, fun r hr x hx hx' => ?_⟩
    · have := hb r hr
      simp only [Region.Contains] at hx hx'
      bv_omega
    · have e : r = ⟨BitVec.ofNat 64 (2 ^ 63) - BitVec.ofNat 64 (2 ^ 20), 2 ^ 20⟩ := by
        have : r ∈ stackBelow (BitVec.ofNat 64 (2 ^ 63)) (2 ^ 20) := hr
        rwa [stackBelow_pos _ (by decide), List.mem_singleton] at this
      subst e
      simp only [Region.Contains] at hx hx'
      bv_omega
  · intro t ht
    obtain ⟨c, hc', rfl⟩ := List.mem_map.mp ht
    obtain ⟨j, -, h₂, h₃⟩ := tablesSym_eq 0 _ c hc'
    change (tablesSym 0 (c₀ :: cs) c.1).toNat % 64 = 0
    rw [h₃, tableAt_toNat (by omega_using [h₂, hcs])]
    omega_using []

/-- A contract that also makes functions' addresses public has the same
precondition. -/
theorem sat_fns {A : Abi isa} {sig : Sig} {f : String} {fns : List String}
    {pre : Curry (sig.words A.ptrBits) (Mem → Prop)} {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}
    (h : ∃ s, (sig.contract A pre post wa stack leak).pre s) :
    ∃ s, (sig.contract (A.withFns (f :: fns)) pre post wa stack leak).pre s := h

end VG.AArch64
