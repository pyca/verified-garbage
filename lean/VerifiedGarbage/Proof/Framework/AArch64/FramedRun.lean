module

public import VerifiedGarbage.Impl.Frame.AArch64
public import VerifiedGarbage.Proof.Framework.AArch64.Unreached
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
import VerifiedGarbage.Proof.Framework.AArch64.StackScratch
public import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.Framework.AArch64.RelCT

/-!
# The run of code with a frame record (AArch64)

`framed_run`: code that runs from the caller's state with the stack pointer
moved down by 16 and `x29` set to it (`inner`) runs in `framed`'s frame. That
state's memory does not have the frame record, but the code cannot tell, since
the record is in no region the code may access, and above every frame of its own
(`Above`). `WP.framed` says the same of what the code establishes, for a
function whose proof steps through its own frame, and `RelCT.framed` of what it
leaks.
-/

@[expose] public section

namespace VG.AArch64

open VG.Impl.Frame.AArch64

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

/-! ## A region of no bytes -/

/-- `rs` and `rs'` permit the same accesses, but those of no bytes. -/
def SameBytes (rs rs' : List Region) : Prop := ∀ a n, 0 < n → (InRegions rs a n ↔ InRegions rs' a n)

theorem SameBytes.push {xs xs' rs rs' : List Region} (h : SameBytes (xs ++ rs) (xs' ++ rs')) (f : Region) :
    SameBytes (xs ++ f :: rs) (xs' ++ f :: rs') := fun a n hn => by
  have h := h a n hn
  simp only [InRegions, List.mem_append, List.mem_cons] at h ⊢
  constructor
  · rintro ⟨r, hr | rfl | hr, hc⟩
    · obtain ⟨q, hq, hc⟩ := h.mp ⟨r, .inl hr, hc⟩; exact ⟨q, hq.imp_right .inr, hc⟩
    · exact ⟨r, .inr (.inl rfl), hc⟩
    · obtain ⟨q, hq, hc⟩ := h.mp ⟨r, .inr hr, hc⟩; exact ⟨q, hq.imp_right .inr, hc⟩
  · rintro ⟨r, hr | rfl | hr, hc⟩
    · obtain ⟨q, hq, hc⟩ := h.mpr ⟨r, .inl hr, hc⟩; exact ⟨q, hq.imp_right .inr, hc⟩
    · exact ⟨r, .inr (.inl rfl), hc⟩
    · obtain ⟨q, hq, hc⟩ := h.mpr ⟨r, .inr hr, hc⟩; exact ⟨q, hq.imp_right .inr, hc⟩

/-- A region of no bytes permits none. -/
theorem SameBytes.drop {r : Region} (hr : r.len = 0) (xs rs : List Region) : SameBytes (xs ++ r :: rs) (xs ++ rs) := fun a n hn => by
  simp only [InRegions, List.mem_append, List.mem_cons]
  constructor
  · rintro ⟨q, hq | rfl | hq, hc⟩
    · exact ⟨q, .inl hq, hc⟩
    · simp only [Region.Contains, hr] at hc; omega_using [hc, hn]
    · exact ⟨q, .inr hq, hc⟩
  · rintro ⟨q, hq, hc⟩; exact ⟨q, hq.imp_right .inr, hc⟩

section
variable {rd wr : List Region}

theorem load_same {s : State} (h : SameBytes (s.rd ++ s.wr) (rd ++ wr)) {n : Nat} (hn : 0 < n) (x : Addr) :
    (s.withRegions rd wr).load x n = s.load x n := by
  by_cases hi : InRegions (s.rd ++ s.wr) x n
  · simp only [State.load, State.withRegions, hi, (h x n hn).mp hi, ite_true]
  · simp only [State.load, State.withRegions, hi, mt (h x n hn).mpr hi, ite_false]

theorem store_same {s : State} (h : SameBytes s.wr wr) {n : Nat} (hn : 0 < n) (x : Addr) (v : BitVec (8 * n)) :
    (s.withRegions rd wr).store x n v = (s.store x n v).map (·.withRegions rd wr) := by
  by_cases hi : InRegions s.wr x n
  · simp only [State.store, State.withRegions, hi, (h x n hn).mp hi, ite_true, Option.map_some]
  · simp only [State.store, State.withRegions, hi, mt (h x n hn).mpr hi, ite_false, Option.map_none]

theorem store_wr {s s' : State} {x : Addr} {n : Nat} {v : BitVec (8 * n)} (h : s.store x n v = some s') : s'.wr = s.wr := by
  simp only [State.store] at h
  split at h <;> cases h
  rfl

/-- A store, then what `f` does, which is what `g` does from the other regions. -/
theorem store_bind_same {s : State} (hw : SameBytes s.wr wr) {n : Nat} (hn : 0 < n) (x : Addr) (v : BitVec (8 * n))
    {f g : State → Option State}
    (hf : ∀ s₁ : State, SameBytes s₁.wr wr → f (s₁.withRegions rd wr) = (g s₁).map (·.withRegions rd wr)) :
    ((s.withRegions rd wr).store x n v).bind f = ((s.store x n v).bind g).map (·.withRegions rd wr) := by
  rw [store_same hw hn]
  cases o : s.store x n v with
  | none => rfl
  | some s₁ => exact hf s₁ (by rw [store_wr o]; exact hw)

theorem exec_same {s : State} (h : SameBytes (s.rd ++ s.wr) (rd ++ wr)) (hw : SameBytes s.wr wr) (i : Instr) :
    exec i (s.withRegions rd wr) = (exec i s).map (·.withRegions rd wr) := by
  have hr : ∀ sz r, (s.withRegions rd wr).read sz r = s.read sz r := fun _ _ => rfl
  have hg : (s.withRegions rd wr).gpr = s.gpr := rfl
  have ha : ∀ b n off, addr (s.withRegions rd wr) b n off = addr s b n off := fun _ _ _ => rfl
  have hsz : ∀ sz : Size, 0 < sz.bytes := fun sz => by cases sz <;> decide
  have hsp : (s.withRegions rd wr).sp = s.sp := rfl
  have hv : (s.withRegions rd wr).v = s.v := rfl
  have hh : ∀ c : CondCode, c.holds (s.withRegions rd wr) = c.holds s := fun c => by cases c <;> rfl
  have hl := fun sz => load_same h (hsz sz)
  have hl₁ := load_same h (n := 1) (by decide)
  have hl₂ := load_same h (n := 2) (by decide)
  have hl₄ := load_same h (n := 4) (by decide)
  have hl₈ := load_same h (n := 8) (by decide)
  have hl₁₆ := load_same h (n := 16) (by decide)
  have hs := fun sz => store_same (rd := rd) hw (hsz sz)
  have hs₁ := store_same (rd := rd) hw (n := 1) (by decide)
  have hs₂ := store_same (rd := rd) hw (n := 2) (by decide)
  have hs₄ := store_same (rd := rd) hw (n := 4) (by decide)
  have hs₈ := store_same (rd := rd) hw (n := 8) (by decide)
  have hs₁₆ := store_same (rd := rd) hw (n := 16) (by decide)
  have hmz : ∀ ms : MemSize, 0 < ms.bytes := fun ms => by cases ms <;> decide
  have hlm := fun ms => load_same h (hmz ms)
  have hsm := fun ms => store_same (rd := rd) hw (hmz ms)
  have hr' : ∀ ms n m sc, addrR (s.withRegions rd wr) ms n m sc = addrR s ms n m sc := fun _ _ _ _ => rfl
  cases i
  case vop op =>
    have : op.eval (s.withRegions rd wr) = op.eval s := by cases op <;> rfl
    simp only [exec, this, Option.map_map]; rfl
  case st1x4 t n =>
    exact store_bind_same hw (by decide) _ _ fun _ h₁ => store_bind_same h₁ (by decide) _ _ fun _ h₂ =>
      store_bind_same h₂ (by decide) _ _ fun _ h₃ => store_same h₃ (by decide) _ _
  case st1x4Post t n =>
    exact store_bind_same hw (by decide) _ _ fun _ h₁ => store_bind_same h₁ (by decide) _ _ fun _ h₂ =>
      store_bind_same h₂ (by decide) _ _ fun _ h₃ => by
        rw [store_same h₃ (by decide), Option.map_map, Option.map_map]; rfl
  all_goals try simp only [reduceExec, hr, hg, ha, hv, hl, hl₁, hl₂, hl₄, hl₈, hl₁₆, hs, hs₁, hs₂, hs₄, hs₈, hs₁₆, hsp, hh, hlm, hsm, hr',
    Option.map_some, Option.map_none, Option.map_bind]
  all_goals try rfl
  case ld1x4 | ld1x4Post =>
    generalize s.load _ _ = o₀; generalize s.load _ _ = o₁; generalize s.load _ _ = o₂; generalize s.load _ _ = o₃
    cases o₀ <;> cases o₁ <;> cases o₂ <;> cases o₃ <;> rfl
  case st1Post | st1PostR => rw [Option.map_map, Option.map_map]; rfl
  case ccmp c | ccmpR c => split <;> [split <;> rfl; rfl]
  all_goals try (rw [apply_ite (Option.map _)]; rfl)
  case ldr | ldrb | ldrh | ldrsh | ldrq | ldrd =>
    refine congrArg _ (funext fun x => ?_)
    rw [Function.comp_apply]; generalize s.load _ _ = o; cases o <;> rfl
  case ldurh | ldurq | ldur | ldrR | ldrshR | ld1Post | ldrdR | ld1 | ld1PostR | ld1rPost => generalize s.load _ _ = o; cases o <;> rfl
  all_goals rw [apply_ite (Option.map _)]; congr 1
  case ldrSp | ldrbSp | ldrSp32 => generalize s.load _ _ = o; cases o <;> rfl
  case ldrPost | ldrdPost => generalize s.load _ _ = o; cases o <;> rfl
  case strPost => rw [Option.map_map, Option.map_map]; rfl
  case ldp t₁ t₂ n off | ldp32 t₁ t₂ n off | ldpq t₁ t₂ n off | ldpqPost t₁ t₂ n off | ldpPost t₁ t₂ n off | ldpSp t₁ t₂ off =>
    generalize s.load _ _ = o; generalize s.load _ _ = o'; cases o <;> cases o' <;> rfl
  case stp t₁ t₂ n off | stp32 t₁ t₂ n off =>
    cases o : s.store _ _ _ with
    | none => rfl
    | some s₁ => exact store_same (s := s₁) (by rw [store_wr o]; exact hw) (by decide) _ _
  case stpq t₁ t₂ n off | stpz n off =>
    cases o : s.store _ _ _ with
    | none => rfl
    | some s₁ => exact store_same (s := s₁) (by rw [store_wr o]; exact hw) (by decide) _ _
  case stpqPost t₁ t₂ n off =>
    cases o : s.store _ _ _ with
    | none => rfl
    | some s₁ =>
      simp only [Option.map_some, Option.bind_some,
        store_same (rd := rd) (s := s₁) (n := 16) (by rw [store_wr o]; exact hw) (by decide), Option.map_map]
      generalize s₁.store _ _ _ = o; cases o <;> rfl

theorem execBlock_same : ∀ {is : List Instr} {s s' : State} {t : List Leak}, SameBytes (s.rd ++ s.wr) (rd ++ wr) → SameBytes s.wr wr →
    execBlock isa is s = some (s', t) → execBlock isa is (s.withRegions rd wr) = some (s'.withRegions rd wr, t)
  | [], _, _, _, _, _, h => by
    simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at h ⊢
    exact ⟨h.1 ▸ rfl, h.2⟩
  | i :: is, s, s', t, hr, hw, h => by
    simp only [execBlock] at h ⊢
    simp only [isa, exec_same hr hw, addrs_withRegions] at h ⊢
    cases e : exec i s with
    | none => rw [e] at h; cases h
    | some s₁ =>
      obtain ⟨r, w, -⟩ := exec_regions e
      rw [e] at h
      simp only [Option.map_some, Option.map_eq_some_iff] at h ⊢
      obtain ⟨⟨q, t₁⟩, h₁, h₂⟩ := h
      cases h₂
      exact ⟨_, execBlock_same (by rwa [r, w]) (by rwa [w]) h₁, rfl⟩

/-- Code runs the same with a region of no bytes more or less. -/
theorem Exec.same {c : Prog isa} {s s' : State} {t : List Leak} (h : Exec isa c s t s') : ∀ {rd wr : List Region},
    SameBytes (s.rd ++ s.wr) (rd ++ wr) → SameBytes s.wr wr → Exec isa c (s.withRegions rd wr) t (s'.withRegions rd wr) := by
  induction h with
  | block h => exact fun hr hw => .block (execBlock_same hr hw h)
  | seq h₁ _ ih₁ ih₂ =>
    intro rd wr hr hw
    obtain ⟨r₁, w₁, -⟩ := Exec.rdwr h₁
    exact .seq (ih₁ hr hw) (ih₂ (by rwa [r₁, w₁]) (by rwa [w₁]))
  | iteT he _ ih => exact fun hr hw => .iteT ((eval_withRegions _ _ _ _).trans he) (ih hr hw)
  | iteF he _ ih => exact fun hr hw => .iteF ((eval_withRegions _ _ _ _).trans he) (ih hr hw)
  | loopExit _ he ih => exact fun hr hw => .loopExit (ih hr hw) ((eval_withRegions _ _ _ _).trans he)
  | loopNext h₁ he _ ih₁ ih₂ =>
    intro rd wr hr hw
    obtain ⟨r₁, w₁, -⟩ := Exec.rdwr h₁
    exact .loopNext (ih₁ hr hw) ((eval_withRegions _ _ _ _).trans he) (ih₂ (by rwa [r₁, w₁]) (by rwa [w₁]))
  | @call n _ s s₁ s₂ s' _ hc _ hq ih =>
    intro rd wr hr hw
    obtain ⟨r₁, w₁, hc'⟩ := regionModel.call_widen hc
    obtain ⟨-, -, hq'⟩ := regionModel.ret_widen hq
    have r₁ : s₁.rd = s.rd := r₁
    have w₁ : s₁.wr = s.wr := w₁
    have x := ih (rd := rd) (wr := wr) (by rwa [r₁, w₁]) (by rwa [w₁])
    have hc' : isa.call (s.withRegions rd wr) = some (s₁.withRegions rd wr) := hc' rd wr
    have hq' : isa.ret (s₁.withRegions rd wr) (s₂.withRegions rd wr) = some (s'.withRegions rd wr) := hq' rd wr
    have := Exec.call (M := isa) (name := n) hc' x hq'
    exact this
  | @frame i j _ s _ s₂ _ _ hp _ hq ih =>
    intro rd wr hr hw
    obtain ⟨f, r₁, w₁, hp'⟩ := push_widen hp
    have hb := ih (rd := rd) (wr := f :: wr) (by rw [r₁, w₁]; exact hr.push f)
      (by rw [w₁]; exact SameBytes.push (xs := []) (xs' := []) hw f)
    have := Exec.frame (M := isa) (hp' rd wr) hb (pop_widen hq rd (wr := f :: wr) (by rw [w₁]; rfl))
    have h₁ : isa.addrs i (s.withRegions rd wr) = isa.addrs i s := addrs_withRegions ..
    have h₂ : isa.addrs j (s₂.withRegions rd (f :: wr)) = isa.addrs j s₂ := addrs_withRegions ..
    rwa [h₁, h₂] at this
  | @icall i n _ nx s₀ s₁ s₂ s' _ hi hc _ hq ih =>
    intro rd wr hr hw
    obtain ⟨r₁, w₁, hc'⟩ := regionModel.call_widen hc
    obtain ⟨-, -, hq'⟩ := regionModel.ret_widen hq
    have hi' : isa.icall i (s₀.withRegions rd wr) = isa.icall i s₀ := by cases i <;> rfl
    have h₁ : isa.addrs i (s₀.withRegions rd wr) = isa.addrs i s₀ := addrs_withRegions ..
    have r₁ : s₁.rd = s₀.rd := r₁
    have w₁ : s₁.wr = s₀.wr := w₁
    have x := ih (rd := rd) (wr := wr) (by rwa [r₁, w₁]) (by rwa [w₁])
    have hc' : isa.call (s₀.withRegions rd wr) = some (s₁.withRegions rd wr) := hc' rd wr
    have hq' : isa.ret (s₁.withRegions rd wr) (s₂.withRegions rd wr) = some (s'.withRegions rd wr) := hq' rd wr
    have := Exec.icall (M := isa) (next := nx) (hi'.trans hi) hc' x hq'
    rwa [h₁] at this
  | @icallNext i _ _ _ _ _ s₀ _ _ _ hi hne _ ih =>
    intro rd wr hr hw
    have hi' : isa.icall i (s₀.withRegions rd wr) = isa.icall i s₀ := by cases i <;> rfl
    exact .icallNext (hi'.trans hi) hne (ih hr hw)

end

/-! ## The run of a framed function, taken apart -/

theorem seq_inv {a b : Prog isa} {s s' : State} {t : List Leak} (e : Exec isa (.seq a b) s t s') :
    ∃ t₁ t₂ m, t = t₁ ++ t₂ ∧ Exec isa a s t₁ m ∧ Exec isa b m t₂ s' := by
  cases e with | seq x y => exact ⟨_, _, _, rfl, x, y⟩

/-- The code of `framed c` run, from the state its push and `mov x29, sp` leave. -/
theorem framed_code {c : Prog isa} {s s' : State} {t : List Leak} (e : Exec isa (framed c) s t s') :
    16 ≤ s.sp.toNat ∧ ∃ t₁ u, t = (addrs (.pushPair .x29 .x30 16) s).map .addr ++ t₁ ++ (addrs (.popPair .x29 .x30 16) u).map .addr ∧
      Exec isa c (((inner s).withMem (withRecord s)).withRegions s.rd (noBytes s :: s.wr)) t₁ u := by
  cases e with
  | @frame _ _ _ _ s₁ u t₀ _ hp x hq =>
    have hs : 16 ≤ s.sp.toNat ∧ s₁ = recordPushed s := by
      simp only [isa, push] at hp
      split at hp <;> cases hp
      rename_i h
      exact ⟨h.2.2.2, rfl⟩
    obtain ⟨hs, rfl⟩ := hs
    refine ⟨hs, _, _, rfl, ?_⟩
    obtain ⟨t₁, t₂, m, rfl, x₁, x₂⟩ := seq_inv x
    cases x₁ with
    | block h =>
      simp only [execBlock, isa, reduceExec, show (0 : Nat) < 4096 by decide, ite_true, Option.map_some,
        addrs, List.map_nil, List.append_nil, State.write, recordPushed, noBytes, BitVec.add_zero, BitVec.setWidth_eq,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact x₂

/-- `framed_run`, the other way: a run of `framed c` from `s` is one of `c` from `inner s`. -/
theorem framed_inv {c : Prog isa} {s s' : State} {t : List Leak} (hd : ∀ r ∈ s.rd ++ s.wr, (record s).Disjoint r)
    (e : Exec isa (framed c) s t s') :
    ∃ t₁ u m, t = (addrs (.pushPair .x29 .x30 16) s).map .addr ++ t₁ ++ (addrs (.popPair .x29 .x30 16) u).map .addr ∧
      Exec isa c (inner s) t₁ u ∧ s' = framedEnd s u m ∧ ∀ x, m x = if (record s).Contains x 1 then
        lose (withRecord s) (s.sp - BitVec.ofNat 64 16) 16 u.unknowns x else u.mem x := by
  obtain ⟨hs, t₁, u, -, x⟩ := framed_code e
  have x := Exec.same x (rd := s.rd) (wr := s.wr) (SameBytes.drop rfl s.rd s.wr) (SameBytes.drop rfl [] s.wr)
  have hA : Above (fun x => (record s).Contains x 1) ((inner s).withMem (withRecord s)) := ⟨fun r hr x hx hX => hd r hr x hX hx,
    fun x hx => by
      change (s.sp - BitVec.ofNat 64 16).toNat ≤ x.toNat
      simp only [Region.Contains] at hx
      have := s.sp.isLt
      bv_omega⟩
  obtain ⟨m', x', -, -⟩ := Exec.above x hA (m := s.mem) fun x hx => withRecord_off s x hx
  obtain ⟨m, y, hm⟩ := framed_run hs hd x'
  obtain ⟨rfl, rfl⟩ := Exec.det e y
  exact ⟨_, _, m, rfl, x', rfl, hm⟩
theorem depth_framed (c : Prog isa) : (framed c).aarch64Depth = c.aarch64Depth + 1 := by
  rw [framed, Code.aarch64Depth, Code.aarch64Depth, Code.aarch64Depth, Nat.zero_max]; rfl

/-- `framed c` establishes what `c` does from `inner s`, once `x29`, `x30` and
the stack pointer are the caller's again, whatever memory `m` that differs from
`c`'s only in the record, and whatever unknowns, the state then has. -/
theorem WP.framed {c : Prog isa} {s : State} {Q : State → Prop} (hsp : 16 ≤ s.sp.toNat)
    (hd : ∀ r ∈ s.rd ++ s.wr, (record s).Disjoint r)
    (h : WP isa c (inner s) fun u => ∀ m, Frame [record s] u.mem m → Q (framedEnd s u m)) :
    WP isa (framed c) s Q := by
  obtain ⟨t, u, he, hq⟩ := h
  obtain ⟨m, e, hm⟩ := framed_run hsp hd he
  exact ⟨_, _, e, hq m fun x hx => by rw [hm, ite_eq_right (hx _ (List.mem_singleton_self _))]⟩

/-- `framed` returns a register as its code found it, if the code does so but for `x30`. -/
theorem framedEnd_kept {s u : State} {m : Mem} {r : Reg} (h : r ≠ .x30 → u.gpr r = (inner s).gpr r) :
    (framedEnd s u m).gpr r = s.gpr r := by
  simp only [framedEnd]
  by_cases h₁ : r = .x30
  · rw [ite_eq_left h₁, h₁]
  · by_cases h₂ : r = .x29
    · rw [ite_eq_right h₁, ite_eq_left h₂, h₂]
    · rw [ite_eq_right h₁, ite_eq_right h₂, h h₁]
      exact ite_eq_right h₂

/-- A frame record leaks only `sp`. -/
theorem RelCT.framed {c : Prog isa} {P R : State → State → Prop} (hsp : ∀ a b, P a b → a.sp = b.sp)
    (hb : RelCT isa (fun a b => ∃ s t, P s t ∧
      a = { recordPushed s with gpr := (inner s).gpr } ∧ b = { recordPushed t with gpr := (inner t).gpr }) c R) :
    RelCT isa P (framed c) fun _ _ => True := by
  intro s t ts tt s' t' hp es et
  have push_eq : ∀ {a b : State}, isa.push (.pushPair .x29 .x30 16) a = some b → b = recordPushed a := by
    intro a b h
    simp only [isa, push] at h
    split at h <;> cases h
    rfl
  have set_eq : ∀ {a b : State} {l : List Leak}, Exec isa (.block [.addSp .x29 0]) (recordPushed a) l b →
      l = [] ∧ b = { recordPushed a with gpr := (inner a).gpr } := by
    intro a b l h
    cases h with
    | block h =>
      simp only [execBlock, isa, reduceExec, show (0 : Nat) < 4096 by decide, ite_true, Option.map_some,
        addrs, List.map_nil, List.append_nil, State.write, recordPushed, BitVec.add_zero, BitVec.setWidth_eq,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl⟩
  cases es with
  | frame ps bs qs =>
    cases et with
    | frame pt bt qt =>
      obtain rfl := push_eq ps
      obtain rfl := push_eq pt
      cases bs with
      | seq s₁ s₂ =>
        cases bt with
        | seq t₁ t₂ =>
          obtain ⟨rfl, rfl⟩ := set_eq s₁
          obtain ⟨rfl, rfl⟩ := set_eq t₁
          obtain ⟨rfl, _⟩ := hb _ _ _ _ _ _ ⟨s, t, hp, rfl, rfl⟩ s₂ t₂
          have sp₁ := (Exec.rdwr s₂).2.2
          have sp₂ := (Exec.rdwr t₂).2.2
          have he := hsp s t hp
          refine ⟨?_, trivial⟩
          simp only [addrs, sp₁, sp₂, recordPushed, he]

/-- `framed` around a buffer of `n` bytes (`WP.framed` around `WP.alloc`): the
code runs from `allocated n (inner s)`, and establishes `Q` whatever memory `m`
that differs from its own only in the two frames, the `n + 16` bytes below the
stack pointer, and whatever unknowns. -/
theorem WP.framedAlloc {n : Nat} {c : Prog isa} {s : State} {Q : State → Prop} (hsp : n + 16 ≤ s.sp.toNat)
    (hn : 0 < n ∧ n < 4096 ∧ n % 16 = 0) (hd : ∀ r ∈ s.rd ++ s.wr, (record s).Disjoint r)
    (h : WP isa c (allocated n (inner s)) fun u => ∀ m k, Frame [below s.sp (n + 16)] u.mem m →
      Q (framedEnd s { u with unknowns := k } m)) :
    WP isa (Impl.Frame.AArch64.framed (.frame (.alloc n) c (.free n))) s Q := by
  have hs : (inner s).sp.toNat = s.sp.toNat - 16 := toNat_sub_ofNat' (by omega_using [hsp])
  refine WP.framed (by omega_using [hsp]) hd (WP.alloc hn (by omega_using [hs, hsp])
    (WP.mono h fun u hu m₁ k f₁ m₂ f₂ => ?_))
  have hn' : n + 16 < 2 ^ 64 := by omega_using [hn]
  refine hu m₂ k ((Frame.sub f₁ fun R hR => ?_).trans (Frame.sub f₂ fun R hR => ?_))
  · simp only [List.mem_singleton] at hR; subst hR
    exact ⟨_, List.mem_singleton_self _, below_body s.sp n⟩
  · simp only [List.mem_singleton] at hR; subst hR
    exact ⟨_, List.mem_singleton_self _, below_frame s.sp n hn'⟩

/-- `RelCT.framed` for code verified from `inner`'s states: the run of code that
terminates from there is the one in the frame, whose record adds only addresses
the stack pointer gives. -/
theorem RelCT.framedInner {c : Prog isa} {P R : State → State → Prop} (hsp : ∀ a b, P a b → a.sp = b.sp)
    (hw : ∀ a b, P a b → ∀ s, s = a ∨ s = b → 16 ≤ s.sp.toNat ∧ (∀ r ∈ s.rd ++ s.wr, (record s).Disjoint r) ∧
      WP isa c (inner s) fun _ => True)
    (hb : RelCT isa (fun a b => ∃ s t, P s t ∧ a = inner s ∧ b = inner t) c R) :
    RelCT isa P (Impl.Frame.AArch64.framed c) fun _ _ => True := by
  intro s t ts tt s' t' hp es et
  obtain ⟨s₁, s₂, ls, us, xs, -⟩ := hw s t hp s (.inl rfl)
  obtain ⟨t₁, t₂, lt, ut, xt, -⟩ := hw s t hp t (.inr rfl)
  obtain ⟨_, fs, -⟩ := framed_run s₁ s₂ xs
  obtain ⟨_, ft, -⟩ := framed_run t₁ t₂ xt
  obtain ⟨rfl, -⟩ := hb _ _ _ _ _ _ ⟨s, t, hp, rfl, rfl⟩ xs xt
  obtain ⟨rfl, -⟩ := Exec.det es fs
  obtain ⟨rfl, -⟩ := Exec.det et ft
  have e₁ : us.sp = s.sp - BitVec.ofNat 64 16 := (Exec.rdwr xs).2.2
  have e₂ : ut.sp = t.sp - BitVec.ofNat 64 16 := (Exec.rdwr xt).2.2
  exact ⟨by simp only [addrs, e₁, e₂, hsp s t hp], trivial⟩

/-- `RelCT.framedInner` around a buffer of `n` bytes. -/
theorem RelCT.framedAlloc {n : Nat} {c : Prog isa} {P R : State → State → Prop} (hsp : ∀ a b, P a b → a.sp = b.sp)
    (hn : 0 < n ∧ n < 4096 ∧ n % 16 = 0)
    (hw : ∀ a b, P a b → ∀ s, s = a ∨ s = b → n + 16 ≤ s.sp.toNat ∧ (∀ r ∈ s.rd ++ s.wr, (record s).Disjoint r) ∧
      WP isa c (allocated n (inner s)) fun _ => True)
    (hb : RelCT isa (fun a b => ∃ s t, P s t ∧ a = allocated n (inner s) ∧ b = allocated n (inner t)) c R) :
    RelCT isa P (Impl.Frame.AArch64.framed (.frame (.alloc n) c (.free n))) fun _ _ => True := by
  refine RelCT.framedInner (R := fun _ _ => True) hsp (fun a b hp s hs => ?_) (RelCT.alloc (hb.mono ?_ fun _ _ h => h))
  · obtain ⟨h₁, h₂, h₃⟩ := hw a b hp s hs
    have e : (inner s).sp.toNat = s.sp.toNat - 16 := toNat_sub_ofNat' (by omega_using [h₁])
    exact ⟨by omega_using [h₁], h₂, WP.alloc hn (by omega_using [e, h₁]) (h₃.mono fun _ _ _ _ _ => trivial)⟩
  · rintro _ _ ⟨_, _, ⟨s, t, hp, rfl, rfl⟩, rfl, rfl⟩
    exact ⟨s, t, hp, rfl, rfl⟩

/-! ## Reading the states -/

theorem inner_gpr {s : State} {r : Reg} (h : r ≠ .x29) : (inner s).gpr r = s.gpr r := ite_eq_right h

/-- The callee-saved registers the calling convention's `abiPreserved` names do
not include the frame pointer (`Code.fpSafe` keeps that). -/
theorem inner_preserved {s : State} {r : Reg} (h : r ∈ preserved) : (inner s).gpr r = s.gpr r :=
  inner_gpr fun e => absurd (e ▸ h) (by decide)

theorem framedEnd_gpr {s u : State} {m : Mem} {r : Reg} (h₀ : r ≠ .x30) (h₁ : r ≠ .x29) :
    (framedEnd s u m).gpr r = u.gpr r := by
  simp only [framedEnd, h₀, h₁, ite_false]

/-- `framed` keeps the calling convention if its code does, but for `x30`. -/
theorem framedEnd_abi {s u : State} {m : Mem} (h : ∀ r ∈ preserved, r ≠ .x30 → u.gpr r = s.gpr r)
    (hv : ∀ r ∈ preservedV, (u.v r).extractLsb' 0 64 = (s.v r).extractLsb' 0 64) :
    abiPreserved s (framedEnd s u m) :=
  ⟨fun r hr => framedEnd_kept fun h₀ => (h r hr h₀).trans (inner_preserved hr).symm, rfl, hv⟩

/-- A region apart from the `n` bytes below the stack pointer is apart from the
record. -/
theorem record_disjoint {s : State} {n : Nat} {r : Region} (h : (below s.sp n).Disjoint r)
    (h₁ : 16 ≤ n := by decide) (h₂ : n < 2 ^ 64 := by decide) : (record s).Disjoint r :=
  h.sub_left (below_sub h₁ h₂)

end VG.AArch64
