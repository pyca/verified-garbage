module

public import VerifiedGarbage.Impl.Frame.PPC64LE
public import VerifiedGarbage.Proof.Framework.PPC64LE.Inline
public import VerifiedGarbage.Proof.Framework.PPC64LE.CallAny
public import VerifiedGarbage.Proof.Framework.PPC64LE.Scrub
import VerifiedGarbage.Proof.Framework.PPC64LE.StackScratch
import VerifiedGarbage.Proof.Framework.PPC64LE.Reduce
import VerifiedGarbage.Proof.Framework.Omega

/-!
# The run of code in a frame of its own (64-bit little-endian PowerPC)

`framed_run`: code that runs from the caller's state with the stack pointer
moved down by 32 and the return address in `r0` (`inner`) runs in `framed`'s
frame. That state's memory has neither the return address `framed` saves in
its caller's frame, 16 bytes above the stack pointer, nor the back chain it
stores at the bottom of its frame, but the code cannot tell: neither is in a
region the code may access, and both are at or above its stack pointer, out
of every frame of its own (`Above`).
-/

@[expose] public section

namespace VG.PPC64LE

/-- `s` with the memory `m`. -/
def State.withMem (s : State) (m : Mem) : State := { s with mem := m }

@[simp] theorem State.withMem_mem (s : State) (m : Mem) : (s.withMem m).mem = m := rfl
@[simp] theorem State.withMem_gpr (s : State) (m : Mem) : (s.withMem m).gpr = s.gpr := rfl
@[simp] theorem State.withMem_sp (s : State) (m : Mem) : (s.withMem m).sp = s.sp := rfl
@[simp] theorem State.withMem_lr (s : State) (m : Mem) : (s.withMem m).lr = s.lr := rfl
@[simp] theorem State.withMem_rd (s : State) (m : Mem) : (s.withMem m).rd = s.rd := rfl
@[simp] theorem State.withMem_wr (s : State) (m : Mem) : (s.withMem m).wr = s.wr := rfl
@[simp] theorem State.withMem_unknowns (s : State) (m : Mem) : (s.withMem m).unknowns = s.unknowns := rfl
@[simp] theorem State.withMem_syms (s : State) (m : Mem) : (s.withMem m).syms = s.syms := rfl
@[simp] theorem State.withMem_vpr (s : State) (m : Mem) : (s.withMem m).vpr = s.vpr := rfl

/-- Two memories agree but on the bytes of `X`. -/
def AgreeOff (X : Addr → Prop) (m₁ m₂ : Mem) : Prop := ∀ x, ¬ X x → m₁ x = m₂ x

/-- No byte of `X` is in a region `s` permits; each is at or above its stack
pointer, below which its frames are, or below `L`, below which no frame of
the code goes; and none is in the doubleword 16 bytes above the stack
pointer, where a `pushLr` from `s` stores. -/
structure Above (X : Addr → Prop) (L : Nat) (s : State) : Prop where
  regions : ∀ r ∈ s.rd ++ s.wr, ∀ x, r.Contains x 1 → ¬ X x
  sp : ∀ x, X x → s.sp.toNat ≤ x.toNat ∨ x.toNat < L
  slot : ∀ x, X x → ¬ (Region.mk (s.sp + 16) 8).Contains x 1

section
variable {X : Addr → Prop} {L : Nat}

theorem AgreeOff.write {m₁ m₂ : Mem} (h : AgreeOff X m₁ m₂) (a : Addr) (n : Nat) (v : BitVec (8 * n)) :
    AgreeOff X (m₁.write a n v) (m₂.write a n v) := fun x hx => by
  simp only [Mem.write]; split
  · rfl
  · exact h x hx

theorem AgreeOff.lose {m₁ m₂ : Mem} (h : AgreeOff X m₁ m₂) (a : Addr) (n : Nat) (u : Nat → BitVec 64) :
    AgreeOff X (VG.PPC64LE.lose m₁ a n u) (VG.PPC64LE.lose m₂ a n u) := fun x hx => by
  simp only [VG.PPC64LE.lose]; split
  · split
    · exact h x hx
    · rfl
  · exact h x hx

theorem AgreeOff.chainStores : ∀ (bs : List Nat) {m₁ m₂ : Mem} (v : Addr), AgreeOff X m₁ m₂ →
    AgreeOff X (VG.PPC64LE.chainStores bs m₁ v) (VG.PPC64LE.chainStores bs m₂ v)
  | [], _, _, _, h => h
  | b :: bs, _, _, v, h => by
    simp only [VG.PPC64LE.chainStores]
    exact AgreeOff.chainStores bs _ (h.write _ _ _)

/-- Memories that agree off `X` hold the same `n` bytes at `a` if none of them is in `X`. -/
theorem read_agree {m₁ m₂ : Mem} (hm : AgreeOff X m₁ m₂) {a : Addr} {n : Nat}
    (hX : ∀ x, (Region.mk a n).Contains x 1 → ¬ X x) : m₁.read a n = m₂.read a n := by
  refine Mem.read_congr fun i hi' => hm _ (hX _ (Region.Contains.byte (b := a) (n := n) ?_ ?_))
  · simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add, Nat.le_refl]
  · rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi'

theorem Above.congr {s s' : State} (h : Above X L s) (hr : s'.rd = s.rd) (hw : s'.wr = s.wr)
    (hs : s'.sp = s.sp) : Above X L s' :=
  ⟨by rw [hr, hw]; exact h.regions, by rw [hs]; exact h.sp, by rw [hs]; exact h.slot⟩

/-- The `n` bytes below the stack pointer, above `L`, hold no byte of `X`. -/
theorem Above.below {s : State} (h : Above X L s) {n : Nat} (hn : L + n ≤ s.sp.toNat) :
    ∀ x, (below s.sp n).Contains x 1 → ¬ X x := fun x hx hX => by
  have h₁ := h.sp x hX
  have h₂ := toNat_sub_ofNat' (Nat.le_trans (Nat.le_add_left n L) hn)
  have h₃ := s.sp.isLt
  simp only [Region.Contains] at hx
  bv_omega

theorem load_above {s : State} (hA : Above X L s) {m : Mem} (hm : AgreeOff X s.mem m) {a : Addr} {n : Nat}
    {v : BitVec (8 * n)} (h : s.load a n = some v) : (s.withMem m).load a n = some v := by
  simp only [State.load] at h ⊢
  split at h <;> [rename_i hi; cases h]
  cases h
  simp only [State.withMem_rd, State.withMem_wr, hi, ite_true, State.withMem_mem, Option.some.injEq]
  obtain ⟨r, hr, hc⟩ := hi
  refine Mem.read_congr fun i hi' => (hm _ (hA.regions r hr _ (hc.byte ?_))).symm
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi'

theorem store_above {s s' : State} (hA : Above X L s) {m : Mem} (hm : AgreeOff X s.mem m) {a : Addr} {n : Nat}
    {v : BitVec (8 * n)} (h : s.store a n v = some s') :
    (s.withMem m).store a n v = some (s'.withMem (m.write a n v)) ∧ AgreeOff X s'.mem (m.write a n v) ∧
      ∀ x, X x → s'.mem x = s.mem x := by
  simp only [State.store] at h
  split at h <;> [rename_i hi; cases h]
  cases h
  refine ⟨?_, hm.write _ _ _, fun x hx => ?_⟩
  · simp only [State.store, State.withMem_wr, hi, ite_true]; rfl
  · obtain ⟨r, hr, hc⟩ := hi
    exact Mem.write_apply fun h' => hA.regions r (List.mem_append_right _ hr) x (hc.byte h') hx

/-- An instruction run with other bytes in `X`, which no region holds, runs
the same, and changes no byte of `X`. -/
theorem exec_above {i : Instr} {s s' : State} (hA : Above X L s) {m : Mem} (hm : AgreeOff X s.mem m)
    (h : exec i s = some s') :
    ∃ m', exec i (s.withMem m) = some (s'.withMem m') ∧ AgreeOff X s'.mem m' ∧
      ∀ x, X x → s'.mem x = s.mem x := by
  cases i with
  | load sz t n off | lbz t n off | lxvd2x t n off =>
    simp only [reduceExec, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
    obtain ⟨a, ha, v, hv, rfl⟩ := h
    exact ⟨m, ⟨a, ha, v, load_above hA hm hv, rfl⟩, hm, fun _ _ => rfl⟩
  | loadRev sz t a b =>
    cases sz <;>
    · simp only [reduceExec, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
      obtain ⟨a, ha, v, hv, rfl⟩ := h
      exact ⟨m, ⟨a, ha, v, load_above hA hm hv, rfl⟩, hm, fun _ _ => rfl⟩
  | store sz t n off | stb t n off | stxvd2x t n off =>
    simp only [reduceExec, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨a, ha, hs⟩ := h
    obtain ⟨e, ag, k⟩ := store_above hA hm hs
    exact ⟨_, ⟨a, ha, e⟩, ag, k⟩
  | dcbz a b =>
    simp only [reduceExec, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨a, ha, hs⟩ := h
    obtain ⟨e, ag, k⟩ := store_above hA hm hs
    exact ⟨_, ⟨a, ha, e⟩, ag, k⟩
  | storeRev sz t a b =>
    cases sz <;>
    · simp only [reduceExec, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨a, ha, hs⟩ := h
      obtain ⟨e, ag, k⟩ := store_above hA hm hs
      exact ⟨_, ⟨a, ha, e⟩, ag, k⟩
  | vop op =>
    simp only [reduceExec, Option.map_eq_some_iff] at h
    obtain ⟨⟨d, v⟩, hv, rfl⟩ := h
    refine ⟨m, ?_, hm, fun _ _ => rfl⟩
    change (op.eval s.vpr).map _ = _
    rw [hv]; rfl
  | push _ | pop _ | alloc _ | free _ | allocDyn _ _ _ | freeDyn | pushLr | popLr | bctrl =>
    simp only [reduceExec, reduceCtorEq] at h
  | xxlogic op d n m' =>
    simp only [reduceExec, Option.some.injEq] at h ⊢; subst h
    cases d <;> exact ⟨m, rfl, hm, fun _ _ => rfl⟩
  | _ =>
    simp only [reduceExec] at h ⊢
    first
    | (simp only [Option.some.injEq] at h; subst h; exact ⟨m, rfl, hm, fun _ _ => rfl⟩)
    | (split at h <;> [skip; cases h]
       simp only [Option.some.injEq] at h; subst h
       split <;> [exact ⟨m, rfl, hm, fun _ _ => rfl⟩; (exfalso; simp_all)])

theorem addrs_withMem (i : Instr) (s : State) (m : Mem) : addrs i (s.withMem m) = addrs i s := by
  cases i <;> rfl

theorem execBlock_above : ∀ {is : List Instr} {s s' : State} {t : List Leak}, Above X L s →
    ∀ {m : Mem}, AgreeOff X s.mem m → execBlock isa is s = some (s', t) →
      ∃ m', execBlock isa is (s.withMem m) = some (s'.withMem m', t) ∧ AgreeOff X s'.mem m' ∧
        ∀ x, X x → s'.mem x = s.mem x
  | [], _, _, _, _, m, hm, h => by
    simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨m, rfl, hm, fun _ _ => rfl⟩
  | i :: is, s, s', t, hA, m, hm, h => by
    simp only [execBlock] at h
    split at h <;> [cases h; skip]
    rename_i s₁ he
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨s₂, t₂⟩, h2, heq⟩ := h
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    obtain ⟨m₁, e₁, a₁, k₁⟩ := exec_above hA hm he
    obtain ⟨r₁, w₁, p₁, -⟩ := exec_regions he
    obtain ⟨m₂, e₂, a₂, k₂⟩ := execBlock_above (hA.congr r₁ w₁ p₁) a₁ h2
    refine ⟨m₂, ?_, a₂, fun x hx => (k₂ x hx).trans (k₁ x hx)⟩
    simp only [execBlock, isa, e₁, e₂, Option.map_some, addrs_withMem]

/-- What a frame's push does to the stack: it moves the stack pointer down
by `n` bytes, at least 32 and at most the stack pointer, puts the region
above the frame's header at the head of `wr`, and changes memory only in
the frame and in the doubleword 16 bytes above the stack pointer. -/
theorem push_shape {i : Instr} {s s₁ : State} (h : isa.push i s = some s₁) :
    ∃ n, 32 ≤ n ∧ n ≤ frameBytes i ∧ n ≤ s.sp.toNat ∧ s₁.sp = s.sp - BitVec.ofNat 64 n ∧ s₁.rd = s.rd ∧
      s₁.wr = ⟨s₁.sp + 32, n - 32⟩ :: s.wr ∧
      ∀ x, ¬ (below s.sp n).Contains x 1 → ¬ (Region.mk (s.sp + 16) 8).Contains x 1 →
        s₁.mem x = s.mem x := by
  cases i <;> simp only [isa, push, reduceCtorEq] at h
  case push r =>
    split at h <;> [rename_i hc; cases h]
    cases h
    refine ⟨48, by decide, Nat.le_refl _, hc, rfl, rfl, rfl, fun x hx _ => ?_⟩
    simp only [Region.Contains] at hx
    dsimp only
    rw [Mem.write_apply ?_, Mem.write_apply ?_] <;> bv_omega
  case alloc bytes =>
    split at h <;> [rename_i hc; cases h]
    cases h
    obtain ⟨h1, -, h3, h4⟩ := hc
    refine ⟨bytes, by omega_using [h1], Nat.le_refl _, h4, rfl, rfl, rfl, fun x hx _ => ?_⟩
    have hf := Frame.chainStores (frameSteps 4096 bytes) s.mem s.sp
      (fun b hb => by have := frameSteps_page_ge h3 b hb; omega_using [this]) (by rw [frameSteps_sum]; exact h4)
    rw [frameSteps_sum] at hf
    exact hf x fun r hr => by rw [List.mem_singleton.mp hr]; exact hx
  case allocDyn r tmp max =>
    split at h <;> [rename_i hc; cases h]
    cases h
    obtain ⟨h0, hmx, -, hsp, -, -, -⟩ := hc
    have hk : (List.replicate (((s.gpr r).toNat + 31) / probeStep) probeStep).sum ≤
        (s.gpr r).toNat + 32 := by
      rw [sum_replicate]; unfold probeStep; omega_using []
    refine ⟨(s.gpr r).toNat + 32, by omega_using [], by simp only [frameBytes]; omega_using [hmx], hsp, rfl, rfl, by rw [Nat.add_sub_cancel], fun x hx _ => ?_⟩
    have hf := Frame.chainStores _ s.mem s.sp (fun b hb => by rw [List.eq_of_mem_replicate hb]; decide)
      (Nat.le_trans hk hsp)
    simp only [Region.Contains] at hx
    dsimp only
    rw [Mem.write_apply (by bv_omega)]
    refine hf x fun q hq hc => hx ?_
    rw [List.mem_singleton.mp hq] at hc
    exact below_sub hk (by omega_using [hsp, s.sp.isLt]) x hc
  case pushLr =>
    split at h <;> [rename_i hc; cases h]
    cases h
    refine ⟨32, Nat.le_refl _, by simp only [frameBytes]; decide, hc, rfl, rfl, rfl, fun x hx hs => ?_⟩
    simp only [Region.Contains] at hx hs
    dsimp only
    rw [Mem.write_apply ?_, Mem.write_apply ?_] <;> bv_omega

/-- A frame's push writes memory the same way whatever it holds. -/
theorem push_withMem {i : Instr} {s s₁ : State} (h : isa.push i s = some s₁) :
    ∃ W : Mem → Mem, (∀ m m', AgreeOff X m m' → AgreeOff X (W m) (W m')) ∧ s₁.mem = W s.mem ∧
      ∀ m, isa.push i (s.withMem m) = some (s₁.withMem (W m)) := by
  cases i <;> simp only [isa, push, reduceCtorEq] at h
  case push r =>
    split at h <;> [rename_i hc; cases h]
    cases h
    refine ⟨fun m => (m.write _ 8 s.sp).write _ 8 (s.gpr r), fun m m' h => (h.write _ _ _).write _ _ _,
      rfl, fun m => ?_⟩
    simp only [isa, push, State.withMem_gpr, State.withMem_sp, hc, ite_true]
    rfl
  case alloc bytes =>
    split at h <;> [rename_i hc; cases h]
    cases h
    refine ⟨fun m => VG.PPC64LE.chainStores _ m s.sp, fun m m' h => h.chainStores _ _, rfl, fun m => ?_⟩
    simp only [isa, push, State.withMem_sp, hc, and_self, ite_true]
    rfl
  case allocDyn r tmp max =>
    split at h <;> [rename_i hc; cases h]
    cases h
    refine ⟨fun m => (VG.PPC64LE.chainStores _ m s.sp).write _ 8 s.sp,
      fun m m' h => (h.chainStores _ _).write _ _ _, rfl, fun m => ?_⟩
    simp only [isa, push, State.withMem_gpr, State.withMem_sp, hc, ne_eq, not_false_eq_true, and_self, ite_true]
    rfl
  case pushLr =>
    split at h <;> [rename_i hc; cases h]
    cases h
    refine ⟨fun m => (m.write _ 8 s.lr).write _ 8 s.sp, fun m m' h => (h.write _ _ _).write _ _ _,
      rfl, fun m => ?_⟩
    simp only [isa, push, State.withMem_sp, hc, ite_true]
    rfl

/-- A frame's pop, of a frame of `n` bytes none of which is in `X`, runs the
same with other bytes in `X`. -/
theorem pop_withMem {j : Instr} {s₁ s₂ s' : State} {n : Nat} (h : isa.pop j s₁ s₂ = some s')
    (hd : s₁.wr.head? = some ⟨s₁.sp + 32, n - 32⟩) (hn : 32 ≤ n) {m : Mem}
    (hm : AgreeOff X s₂.mem m) (hX : ∀ x, (Region.mk s₂.sp n).Contains x 1 → ¬ X x) :
    ∃ m', isa.pop j s₁ (s₂.withMem m) = some (s'.withMem m') ∧ AgreeOff X s'.mem m' := by
  have rd : ∀ k, k + 8 ≤ n → s₂.mem.read (s₂.sp + BitVec.ofNat 64 k) 8 = m.read (s₂.sp + BitVec.ofNat 64 k) 8 :=
    fun k hk => read_agree hm fun x hx => hX x (by simp only [Region.Contains] at hx ⊢; bv_omega)
  cases j <;> simp only [isa, pop, reduceCtorEq] at h
  case pop r =>
    split at h <;> [rename_i hc; cases h]
    cases h
    have h16 : n - 32 = 16 := by
      have := hc.2.2
      rw [hd, Option.some.injEq, Region.mk.injEq] at this
      exact this.2
    have r32 : s₂.mem.read (s₂.sp + 32) 8 = m.read (s₂.sp + 32) 8 := rd 32 (by omega_using [h16, hn])
    rw [hc.1] at r32
    refine ⟨_, ?_, hm.lose _ _ _⟩
    simp only [isa, pop, State.withMem_sp, State.withMem_wr, hc, and_self, ite_true, State.withMem_mem, ← r32]
    rfl
  case popLr =>
    split at h <;> [rename_i hc; cases h]
    cases h
    refine ⟨_, ?_, hm.lose _ _ _⟩
    simp only [isa, pop, State.withMem_sp, State.withMem_wr, hc, and_self, ite_true, State.withMem_mem]
    rfl
  case free bytes =>
    split at h <;> [rename_i hc; cases h]
    cases h
    refine ⟨_, ?_, hm.lose _ _ _⟩
    simp only [isa, pop, State.withMem_sp, State.withMem_wr, hc, and_self, ite_true, State.withMem_mem]
    rfl
  case freeDyn =>
    split at h
    · rename_i b v hh
      split at h <;> [rename_i hc; cases h]
      cases h
      refine ⟨_, ?_, hm.lose _ _ _⟩
      have r0 := rd 0 (by omega_using [hn])
      have h4 := hc.2.2.2
      rw [BitVec.add_zero] at r0
      rw [hc.2.1] at r0 h4
      simp only [isa, pop, State.withMem_sp, State.withMem_wr, hh, State.withMem_mem, ← r0, hc, h4, and_self,
        ite_true]
      rfl
    · cases h

theorem call_withMem {s s₁ : State} (h : isa.call s = some s₁) (m : Mem) :
    isa.call (s.withMem m) = some (s₁.withMem m) := by
  simp only [isa, call, Option.some.injEq] at h ⊢; subst h; rfl

theorem ret_withMem {s₁ s₂ s' : State} (h : isa.ret s₁ s₂ = some s') (m₁ m₂ : Mem) :
    isa.ret (s₁.withMem m₁) (s₂.withMem m₂) = some (s'.withMem m₂) := by
  simp only [isa, ret] at h ⊢
  split at h <;> cases h
  rename_i h
  exact (ite_eq_left h).trans rfl

theorem eval_withMem (c : Cond) (s : State) (m : Mem) : eval c (s.withMem m) = eval c s := by
  cases c <;> rfl

theorem icall_withMem (i : Instr) (s : State) (m : Mem) : isa.icall i (s.withMem m) = isa.icall i s := by
  cases i <;> rfl

theorem pop_withMem_left (j : Instr) (s₁ s₂ : State) (m : Mem) :
    isa.pop j (s₁.withMem m) s₂ = isa.pop j s₁ s₂ := by
  cases j <;> rfl

/-- Code run with other bytes in `X`, which no region holds and which are
above the stack pointer, runs the same, and changes no byte of `X`. -/
theorem Exec.above {c : Prog isa} {s s' : State} {t : List Leak} (h : Exec isa c s t s') :
    Above X L s → L + c.ppc64leDepth ≤ s.sp.toNat → ∀ {m : Mem}, AgreeOff X s.mem m →
      ∃ m', Exec isa c (s.withMem m) t (s'.withMem m') ∧ AgreeOff X s'.mem m' ∧
        ∀ x, X x → s'.mem x = s.mem x := by
  induction h with
  | block hb =>
    intro hA _ m hm
    obtain ⟨m', e, a, k⟩ := execBlock_above hA hm hb
    exact ⟨m', .block e, a, k⟩
  | seq h₁ _ ih₁ ih₂ =>
    intro hA hL m hm
    simp only [Code.ppc64leDepth] at hL
    obtain ⟨m₁, e₁, a₁, k₁⟩ := ih₁ hA (by omega_using [hL]) hm
    have r := Exec.rdwr h₁
    obtain ⟨m₂, e₂, a₂, k₂⟩ := ih₂ (hA.congr r.1 r.2.1 r.2.2) (by rw [r.2.2]; omega_using [hL]) a₁
    exact ⟨m₂, .seq e₁ e₂, a₂, fun x hx => (k₂ x hx).trans (k₁ x hx)⟩
  | iteT hc _ ih =>
    intro hA hL m hm
    simp only [Code.ppc64leDepth] at hL
    obtain ⟨m', e, a⟩ := ih hA (by omega_using [hL]) hm
    exact ⟨m', .iteT ((eval_withMem _ _ _).trans hc) e, a⟩
  | iteF hc _ ih =>
    intro hA hL m hm
    simp only [Code.ppc64leDepth] at hL
    obtain ⟨m', e, a⟩ := ih hA (by omega_using [hL]) hm
    exact ⟨m', .iteF ((eval_withMem _ _ _).trans hc) e, a⟩
  | loopExit _ hc ih =>
    intro hA hL m hm
    simp only [Code.ppc64leDepth] at hL
    obtain ⟨m', e, a⟩ := ih hA hL hm
    exact ⟨m', .loopExit e ((eval_withMem _ _ _).trans hc), a⟩
  | loopNext h₁ hc _ ih₁ ih₂ =>
    intro hA hL m hm
    obtain ⟨m₁, e₁, a₁, k₁⟩ := ih₁ hA (by simp only [Code.ppc64leDepth] at hL; exact hL) hm
    have r := Exec.rdwr h₁
    obtain ⟨m₂, e₂, a₂, k₂⟩ := ih₂ (hA.congr r.1 r.2.1 r.2.2) (by rw [r.2.2]; exact hL) a₁
    exact ⟨m₂, .loopNext e₁ ((eval_withMem _ _ _).trans hc) e₂, a₂, fun x hx => (k₂ x hx).trans (k₁ x hx)⟩
  | @call name _ _ _ _ _ _ hc _ hr ih =>
    intro hA hL m hm
    simp only [Code.ppc64leDepth] at hL
    obtain ⟨r1, r2, r3, r4, -⟩ := call_eq hc
    obtain ⟨m', e, a, k⟩ := ih (hA.congr r1 r2 r3) (by rw [r3]; exact hL) (r4 ▸ hm)
    obtain rfl := ret_eq hr
    have ex := Exec.call (M := isa) (name := name) (call_withMem hc m) e (ret_withMem hr m m')
    exact ⟨m', ex, a, fun x hx => (k x hx).trans (by rw [r4])⟩
  | @frame i j _ s s₁ s₂ s' _ hp hb hq ih =>
    intro hA hL m hm
    simp only [Code.ppc64leDepth] at hL
    obtain ⟨W, hW, e₁, hp'⟩ := push_withMem (X := X) hp
    obtain ⟨n, h32, hnf, hn, p₁, r₁, w₁, f₁⟩ := push_shape hp
    have hLn : L + n ≤ s.sp.toNat := by omega_using [hL, hnf]
    have hB := hA.below hLn
    have hsp₁ : s₁.sp.toNat = s.sp.toNat - n := by rw [p₁, toNat_sub_ofNat' hn]
    have hA₁ : Above X L s₁ := ⟨fun r hr x hx => by
        rw [r₁, w₁] at hr
        simp only [List.mem_append, List.mem_cons] at hr
        rcases hr with hr | rfl | hr
        · exact hA.regions r (List.mem_append_left _ hr) x hx
        · refine hB x ?_
          simp only [Region.Contains] at hx ⊢
          rw [p₁] at hx
          bv_omega
        · exact hA.regions r (List.mem_append_right _ hr) x hx,
      fun x hx => by
        rw [hsp₁]
        rcases hA.sp x hx with h | h
        · exact .inl (Nat.le_trans (Nat.sub_le _ _) h)
        · exact .inr h,
      fun x hx hc => by
        have h₂ := toNat_sub_ofNat' hn
        have h₃ := s.sp.isLt
        simp only [Region.Contains] at hc
        rw [p₁] at hc
        rcases hA.sp x hx with h₁ | h₁ <;> bv_omega⟩
    obtain ⟨m₂, e₂, a₂, k₂⟩ := ih hA₁ (by rw [hsp₁]; omega_using [hL, hnf]) (by rw [e₁]; exact hW _ _ hm)
    obtain ⟨-, w₂, p₂⟩ := Exec.rdwr hb
    have hX : ∀ x, (Region.mk s₂.sp n).Contains x 1 → ¬ X x := by rw [p₂, p₁]; exact hB
    have hd : s₁.wr.head? = some ⟨s₁.sp + 32, n - 32⟩ := by rw [w₁]; rfl
    obtain ⟨m', e', a'⟩ := pop_withMem hq hd h32 a₂ hX
    refine ⟨m', ?_, a', fun x hx => ?_⟩
    · have ex := Exec.frame (M := isa) (hp' m) e₂ ((pop_withMem_left _ _ _ _).trans e')
      have ha₁ : isa.addrs i (s.withMem m) = isa.addrs i s := addrs_withMem _ _ _
      have ha₂ : isa.addrs j (s₂.withMem m₂) = isa.addrs j s₂ := addrs_withMem _ _ _
      rwa [ha₁, ha₂] at ex
    · obtain ⟨k, hk, f'⟩ := pop_mem hq
      rw [hd, Option.some.injEq, Region.mk.injEq] at hk
      have hkn : k + 32 = n := by omega_using [hk.2, h32]
      rw [hkn, p₁] at f'
      refine (f' x fun r hr hc => ?_).trans ((k₂ x hx).trans (f₁ x (fun hc => hB x hc hx) (hA.slot x hx)))
      simp only [List.mem_singleton] at hr; subst hr; exact hB x hc hx
  | @icall i _ _ next s _ _ _ _ hi hc _ hr ih =>
    intro hA hL m hm
    simp only [Code.ppc64leDepth] at hL
    obtain ⟨r1, r2, r3, r4, -⟩ := call_eq hc
    obtain ⟨m', e, a, k⟩ := ih (hA.congr r1 r2 r3) (by rw [r3]; omega_using [hL]) (r4 ▸ hm)
    obtain rfl := ret_eq hr
    have ex := Exec.icall (M := isa) (next := next) ((icall_withMem _ _ m).trans hi) (call_withMem hc m) e
      (ret_withMem hr m m')
    have ha : isa.addrs i (s.withMem m) = isa.addrs i s := addrs_withMem _ _ _
    rw [ha] at ex
    exact ⟨m', ex, a, fun x hx => (k x hx).trans (by rw [r4])⟩
  | icallNext hi hn _ ih =>
    intro hA hL m hm
    obtain ⟨m', e, a⟩ := ih hA (by simp only [Code.ppc64leDepth] at hL ⊢; omega_using [hL]) hm
    exact ⟨m', .icallNext ((icall_withMem _ _ m).trans hi) hn e, a⟩

end

/-! ## The run of a framed function -/

/-- The state `framed`'s code is verified from: the caller's `s`, with the
stack pointer below `framed`'s frame and the return address in `r0`, as
`pushLr` leaves them. Its memory has neither the return address `pushLr`
saves nor the back chain it stores. -/
def inner (s : State) : State := { s.write .r0 s.lr with sp := s.sp - 32 }

/-- The doubleword of the caller's frame where `framed` saves its return
address, when it is called from `s`. -/
abbrev lrSlot (s : State) : Region := ⟨s.sp + 16, 8⟩

/-- The back chain of `framed`'s frame, when it is called from `s`. -/
abbrev chain (s : State) : Region := ⟨s.sp - 32, 8⟩

/-- The bytes `framed`'s push stores, when it is called from `s`. -/
def Saved (s : State) (x : Addr) : Prop := (lrSlot s).Contains x 1 ∨ (chain s).Contains x 1

instance (s : State) (x : Addr) : Decidable (Saved s x) := by unfold Saved; infer_instance

/-- The memory of `s` with what `framed`'s push stores. -/
def withRecord (s : State) : Mem :=
  (s.mem.write (s.sp + 16) 8 s.lr).write (s.sp - 32) 8 s.sp

/-- The region `framed`'s push puts at the head of `wr`: empty. -/
abbrev noBytes (s : State) : Region := ⟨s.sp - 32 + 32, 0⟩

/-- The state `framed` returns in, called from `s`, when its code ends in `u`
from `inner s`, with the memory `m`. -/
def framedEnd (s u : State) (m : Mem) : State :=
  { u with sp := s.sp, rd := s.rd, wr := s.wr, mem := m, unknowns := fun n => u.unknowns (n + 8) }

theorem withRecord_off (s : State) (x : Addr) (hx : ¬ Saved s x) : withRecord s x = s.mem x := by
  simp only [Saved, Region.Contains, not_or] at hx
  simp only [withRecord]
  rw [Mem.write_apply (by bv_omega), Mem.write_apply (by bv_omega)]

theorem sp_sub_add32 (sp : Addr) : sp - 32 + 32 = sp := by bv_omega

/-- A run of `c` from `inner s` is a run of `framed c` from `s`, with the
addresses of `framed`'s push around its trace, which returns with the
caller's stack pointer and permissions, every register as `c` left it, and
the memory as `c` left it, but the return address in the caller's frame and
the frame's bytes, which are lost. -/
theorem framed_run {c : Prog isa} {s u : State} {t : List Leak} (hdep : 56 + c.ppc64leDepth ≤ s.sp.toNat)
    (hd : ∀ r ∈ s.rd ++ s.wr, ∀ x, Saved s x → ¬ r.Contains x 1)
    (he : Exec isa c (inner s) t u) :
    ∃ m, Exec isa (Impl.Frame.PPC64LE.framed c) s
        ((addrs .pushLr s).map .addr ++ t ++ (addrs .popLr u).map .addr)
        (framedEnd s u (lose m (s.sp - 32) 32 u.unknowns)) ∧
      ∀ x, m x = if Saved s x then withRecord s x else u.mem x := by
  have hsp : 32 ≤ s.sp.toNat := by omega_using [hdep]
  have hisp : (inner s).sp.toNat = s.sp.toNat - 32 := toNat_sub_ofNat' hsp
  have hA : Above (Saved s) 24 (inner s) := ⟨fun r hr x hx hX => hd r hr x hX hx,
    fun x hx => by
      rw [hisp]
      have := s.sp.isLt
      simp only [Saved, Region.Contains] at hx
      rcases hx with hx | hx <;> bv_omega,
    fun x hx hc => by
      change (Region.mk (s.sp - 32 + 16) 8).Contains x 1 at hc
      have := s.sp.isLt
      simp only [Saved, Region.Contains] at hx hc
      rcases hx with hx | hx <;> bv_omega⟩
  have hL : 24 + c.ppc64leDepth ≤ (inner s).sp.toNat := by rw [hisp]; omega_using [hdep]
  obtain ⟨m, e, a, -⟩ := Exec.above he hA hL (m := withRecord s) fun x hx => (withRecord_off s x hx).symm
  -- What the push stored is still there.
  have k : ∀ x, Saved s x → m x = withRecord s x :=
    (Exec.above e (hA.congr rfl rfl rfl) hL (m := withRecord s) fun _ _ => rfl).choose_spec.2.2
  obtain ⟨-, -, hs⟩ := Exec.rdwr he
  have hs' : u.sp = s.sp - 32 := hs
  have hpush : isa.push .pushLr s =
      some (((inner s).withMem (withRecord s)).withRegions s.rd (noBytes s :: s.wr)) := by
    simp only [isa, push, hsp, ite_true]; rfl
  have hwid := Exec.widen e (rd := s.rd) (wr := noBytes s :: s.wr)
    (fun a n ⟨r, hr, hc⟩ => ⟨r, by
      simp only [inner, State.withMem_rd, State.withMem_wr, List.mem_append, List.mem_cons] at hr ⊢
      rcases hr with hr | hr
      · exact .inl hr
      · exact .inr (.inr hr), hc⟩)
    (fun a n ⟨r, hr, hc⟩ => ⟨r, List.mem_cons_of_mem _ hr, hc⟩)
  refine ⟨m, ?_, fun x => ?_⟩
  · have hpop : isa.pop .popLr (((inner s).withMem (withRecord s)).withRegions s.rd (noBytes s :: s.wr))
        ((u.withMem m).withRegions s.rd (noBytes s :: s.wr)) =
        some (framedEnd s u (lose m (s.sp - 32) 32 u.unknowns)) := by
      simp only [isa, pop, State.withRegions, State.withMem, inner, State.write, noBytes, hs', List.head?_cons,
        List.tail_cons, and_self, ite_true, framedEnd, sp_sub_add32]
    exact Exec.frame hpush hwid hpop
  · by_cases hx : Saved s x
    · simp only [hx, ite_true]
      exact k x hx
    · simp only [hx, ite_false]
      exact (a x hx).symm

end VG.PPC64LE
