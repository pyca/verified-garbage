module

public import VerifiedGarbage.Impl.Frame.RISCV64
public import VerifiedGarbage.Proof.Framework.RISCV64.Inline
public import VerifiedGarbage.Proof.Framework.RISCV64.Call
import VerifiedGarbage.Proof.Framework.RISCV64.StackScratch
import VerifiedGarbage.Proof.Framework.Omega

/-!
# The run of code with a frame record (64-bit RISC-V)

`framed_run`: code that runs from the caller's state with the stack pointer
moved down by 16 and `s0` set to the caller's stack pointer (`inner`) runs in
`framed`'s frame. That state's memory does not have the frame record, but the
code cannot tell, since the record is in no region the code may access, and
above every frame of its own (`Above`).
-/

@[expose] public section

namespace VG.RISCV64

/-- `s` with the memory `m`. -/
def State.withMem (s : State) (m : Mem) : State := { s with mem := m }

@[simp] theorem State.withMem_mem (s : State) (m : Mem) : (s.withMem m).mem = m := rfl
@[simp] theorem State.withMem_gpr (s : State) (m : Mem) : (s.withMem m).gpr = s.gpr := rfl
@[simp] theorem State.withMem_sp (s : State) (m : Mem) : (s.withMem m).sp = s.sp := rfl
@[simp] theorem State.withMem_rd (s : State) (m : Mem) : (s.withMem m).rd = s.rd := rfl
@[simp] theorem State.withMem_wr (s : State) (m : Mem) : (s.withMem m).wr = s.wr := rfl

/-- Two memories agree but on the bytes of `X`. -/
def AgreeOff (X : Addr → Prop) (m₁ m₂ : Mem) : Prop := ∀ x, ¬ X x → m₁ x = m₂ x

/-- No byte of `X` is in a region `s` permits, and all are at or above its
stack pointer, below which its frames are. -/
structure Above (X : Addr → Prop) (s : State) : Prop where
  regions : ∀ r ∈ s.rd ++ s.wr, ∀ x, r.Contains x 1 → ¬ X x
  sp : ∀ x, X x → s.sp.toNat ≤ x.toNat

section
variable {X : Addr → Prop}

theorem AgreeOff.write {m₁ m₂ : Mem} (h : AgreeOff X m₁ m₂) (a : Addr) (n : Nat) (v : BitVec (8 * n)) :
    AgreeOff X (m₁.write a n v) (m₂.write a n v) := fun x hx => by
  simp only [Mem.write]; split
  · rfl
  · exact h x hx

theorem AgreeOff.lose {m₁ m₂ : Mem} (h : AgreeOff X m₁ m₂) (a : Addr) (n : Nat) (u : Nat → BitVec 64) :
    AgreeOff X (VG.RISCV64.lose m₁ a n u) (VG.RISCV64.lose m₂ a n u) := fun x hx => by
  simp only [VG.RISCV64.lose]; split
  · split
    · exact h x hx
    · rfl
  · exact h x hx

/-- Memories that agree off `X` hold the same `n` bytes at `a` if none of them is in `X`. -/
theorem read_agree {m₁ m₂ : Mem} (hm : AgreeOff X m₁ m₂) {a : Addr} {n : Nat}
    (hX : ∀ x, (Region.mk a n).Contains x 1 → ¬ X x) : m₁.read a n = m₂.read a n := by
  refine Mem.read_congr fun i hi' => hm _ (hX _ (Region.Contains.byte (b := a) (n := n) ?_ ?_))
  · simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add, Nat.le_refl]
  · rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi'

theorem Above.congr {s s' : State} (h : Above X s) (hr : s'.rd = s.rd) (hw : s'.wr = s.wr)
    (hs : s'.sp = s.sp) : Above X s' :=
  ⟨by rw [hr, hw]; exact h.regions, by rw [hs]; exact h.sp⟩

/-- The `n` bytes below the stack pointer are below every byte of `X`. -/
theorem Above.below {s : State} (h : Above X s) {n : Nat} (hn : n ≤ s.sp.toNat) :
    ∀ x, (below s.sp n).Contains x 1 → ¬ X x := fun x hx hX => by
  have h₁ := h.sp x hX
  have h₂ := toNat_sub_ofNat' hn
  have h₃ := s.sp.isLt
  simp only [Region.Contains] at hx
  bv_omega

theorem load_above {s : State} (hA : Above X s) {m : Mem} (hm : AgreeOff X s.mem m) {a : Addr} {n : Nat}
    {v : BitVec (8 * n)} (h : s.load a n = some v) : (s.withMem m).load a n = some v := by
  simp only [State.load] at h ⊢
  split at h <;> [rename_i hi; cases h]
  cases h
  simp only [State.withMem_rd, State.withMem_wr, hi, ite_true, State.withMem_mem, Option.some.injEq]
  obtain ⟨r, hr, hc⟩ := hi
  refine Mem.read_congr fun i hi' => (hm _ (hA.regions r hr _ (hc.byte ?_))).symm
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi'

/-- An instruction run with other bytes in `X`, which no region holds, runs
the same, and changes no byte of `X`. -/
theorem exec_above {i : Instr} {s s' : State} (hA : Above X s) {m : Mem} (hm : AgreeOff X s.mem m)
    (h : exec i s = some s') :
    ∃ m', exec i (s.withMem m) = some (s'.withMem m') ∧ AgreeOff X s'.mem m' ∧
      ∀ x, X x → s'.mem x = s.mem x := by
  cases i with
  | load wd t n off =>
    simp only [exec, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
    obtain ⟨a, ha, v, hv, rfl⟩ := h
    exact ⟨m, ⟨a, ha, v, load_above hA hm hv, rfl⟩, hm, fun _ _ => rfl⟩
  | store wd t n off =>
    simp only [exec, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨a, ha, hs⟩ := h
    simp only [State.store] at hs
    split at hs <;> [rename_i hi; cases hs]
    cases hs
    refine ⟨m.write a _ ((s.gpr t).setWidth (8 * wd.bytes)), ⟨a, ha, ?_⟩, hm.write _ _ _, fun x hx => ?_⟩
    · simp only [State.store, State.withMem_wr, State.withMem_mem, State.withMem_gpr, hi, ite_true]; rfl
    · obtain ⟨r, hr, hc⟩ := hi
      exact Mem.write_apply fun h' => hA.regions r (List.mem_append_right _ hr) x (hc.byte h') hx
  | push _ | pop _ | pushRa _ | popRa _ | alloc _ | free _ | allocDyn _ _ _ | freeDyn | jalr _ =>
    simp only [exec, reduceCtorEq] at h
  | shift op sz d n sh =>
    cases sz <;>
    · simp only [exec] at h ⊢
      split at h <;> [skip; cases h]
      simp only [Option.some.injEq] at h; subst h
      split <;> [exact ⟨m, rfl, hm, fun _ _ => rfl⟩; (exfalso; simp_all)]
  | shiftReg op sz =>
    cases sz <;> simp only [exec, Option.some.injEq] at h ⊢ <;> subst h <;> exact ⟨m, rfl, hm, fun _ _ => rfl⟩
  | _ =>
    simp only [exec] at h ⊢
    first
    | (simp only [Option.some.injEq] at h; subst h; exact ⟨m, rfl, hm, fun _ _ => rfl⟩)
    | (split at h <;> [skip; cases h]
       simp only [Option.some.injEq] at h; subst h
       split <;> [exact ⟨m, rfl, hm, fun _ _ => rfl⟩; (exfalso; simp_all)])

theorem execBlock_above : ∀ {is : List Instr} {s s' : State} {t : List Leak}, Above X s →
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
    have ha : addrs i (s.withMem m) = addrs i s := by cases i <;> rfl
    simp only [execBlock, isa, e₁, e₂, Option.map_some, ha]

/-- A frame's push writes memory the same way whatever it holds, and moves the
stack pointer down by at least 16 bytes, leaving the readable regions. -/
theorem push_withMem {i : Instr} {s s₁ : State} (h : isa.push i s = some s₁) :
    s₁.rd = s.rd ∧ (∃ n, 16 ≤ n ∧ n ≤ s.sp.toNat ∧ s₁.sp = s.sp - BitVec.ofNat 64 n) ∧
    ∃ W : Mem → Mem, (∀ m m', AgreeOff X m m' → AgreeOff X (W m) (W m')) ∧ s₁.mem = W s.mem ∧
      ∀ m, isa.push i (s.withMem m) = some (s₁.withMem (W m)) := by
  cases i <;> simp only [isa, push, reduceCtorEq] at h
  case allocDyn r tmp max =>
    split at h <;> [rename_i hc; cases h]
    cases h
    refine ⟨rfl, ⟨_, by omega_using [], hc.2.2.2.1, rfl⟩, fun m => m.write _ 8 s.sp, fun m m' h => h.write _ _ _,
      rfl, fun m => ?_⟩
    simp only [isa, push, State.withMem_gpr, State.withMem_sp, hc, ne_eq, not_false_eq_true, and_self, ite_true]
    rfl
  case push r =>
    split at h <;> [rename_i hc; cases h]
    cases h
    refine ⟨rfl, ⟨16, Nat.le_refl _, hc, rfl⟩, fun m => m.write _ 8 (s.gpr r), fun m m' h => h.write _ _ _,
      rfl, fun m => ?_⟩
    simp only [isa, push, State.withMem_gpr, State.withMem_sp, hc, ite_true]
    rfl
  case pushRa r =>
    split at h <;> [rename_i hc; cases h]
    cases h
    refine ⟨rfl, ⟨16, Nat.le_refl _, hc, rfl⟩, fun m => (m.write _ 8 (s.gpr .ra)).write _ 8 (s.gpr r),
      fun m m' h => (h.write _ _ _).write _ _ _, rfl, fun m => ?_⟩
    simp only [isa, push, State.withMem_gpr, State.withMem_sp, hc, ite_true]
    rfl
  case alloc bytes =>
    split at h <;> [rename_i hc; cases h]
    cases h
    refine ⟨rfl, ⟨bytes, by omega_using [hc], hc.2.2.2, rfl⟩, id, fun m m' h => h, rfl, fun m => ?_⟩
    simp only [isa, push, State.withMem_gpr, State.withMem_sp, hc, and_self, ite_true]
    rfl

theorem sub16 (sp x : Addr) {k n : Nat} (hk : k + n ≤ 16)
    (hx : (Region.mk (sp + BitVec.ofNat 64 k) n).Contains x 1) : (Region.mk sp 16).Contains x 1 := by
  simp only [Region.Contains] at hx ⊢
  bv_omega

-- Not `:= rfl`, so that `simp` rewrites with it and leaves the kernel no states to compare.
theorem State.write_withMem (s : State) (m : Mem) (r : Reg) (v : BitVec 64) :
    (s.withMem m).write r v = (s.write r v).withMem m := by cases s; rfl

/-- A frame's pop, of the 16 bytes at the stack pointer none of which is in
`X`, runs the same with other bytes in `X`. -/
theorem pop_withMem {j : Instr} {s₁ s₂ s' : State} (h : isa.pop j s₁ s₂ = some s') {m : Mem}
    (hm : AgreeOff X s₂.mem m) (hX : ∀ x, (Region.mk s₂.sp 16).Contains x 1 → ¬ X x) :
    ∃ m', isa.pop j s₁ (s₂.withMem m) = some (s'.withMem m') ∧ AgreeOff X s'.mem m' := by
  have rd : ∀ k, k + 8 ≤ 16 → s₂.mem.read (s₂.sp + BitVec.ofNat 64 k) 8 = m.read (s₂.sp + BitVec.ofNat 64 k) 8 :=
    fun k hk => read_agree hm fun x hx => hX x (sub16 _ _ hk hx)
  have r0 := rd 0 (by decide)
  have r8 : s₂.mem.read (s₂.sp + 8) 8 = m.read (s₂.sp + 8) 8 := rd 8 (by decide)
  rw [BitVec.add_zero] at r0
  cases j <;> simp only [isa, pop, reduceCtorEq] at h
  case pop r =>
    split at h <;> [rename_i hc; cases h]
    cases h
    refine ⟨_, ?_, hm.lose _ _ _⟩
    rw [hc.1] at r8
    simp only [isa, pop, State.withMem_sp, State.withMem_wr, hc, and_self, ite_true, State.withMem_mem, ← r8]
    simp only [State.write_withMem]
    rfl
  case popRa r =>
    split at h <;> [rename_i hc; cases h]
    cases h
    refine ⟨_, ?_, hm.lose _ _ _⟩
    rw [hc.2.1] at r0 r8
    simp only [isa, pop, State.withMem_sp, State.withMem_wr, hc, ne_eq, not_false_eq_true, and_self, ite_true,
      State.withMem_mem, ← r8, ← r0]
    simp only [State.write_withMem]
    rfl
  case free bytes =>
    split at h <;> [rename_i hc; cases h]
    cases h
    refine ⟨_, ?_, hm.lose _ _ _⟩
    simp only [isa, pop, State.withMem_sp, State.withMem_wr, hc, and_self, ite_true, State.withMem_mem]
    rfl
  case freeDyn =>
    split at h
    · rename_i b v hd
      split at h <;> [rename_i hc; cases h]
      cases h
      refine ⟨_, ?_, hm.lose _ _ _⟩
      have h4 := hc.2.2.2
      rw [hc.2.1] at r0 h4
      simp only [isa, pop, State.withMem_sp, State.withMem_wr, hd, State.withMem_mem, ← r0, hc, h4, and_self,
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

theorem addrs_withMem (i : Instr) (s : State) (m : Mem) : addrs i (s.withMem m) = addrs i s := by
  cases i <;> rfl

theorem pop_withMem_left (j : Instr) (s₁ s₂ : State) (m : Mem) :
    isa.pop j (s₁.withMem m) s₂ = isa.pop j s₁ s₂ := by
  cases j <;> rfl

/-- Code run with other bytes in `X`, which no region holds and which are
above the stack pointer, runs the same, and changes no byte of `X`. -/
theorem Exec.above {c : Prog isa} {s s' : State} {t : List Leak} (h : Exec isa c s t s') :
    Above X s → ∀ {m : Mem}, AgreeOff X s.mem m →
      ∃ m', Exec isa c (s.withMem m) t (s'.withMem m') ∧ AgreeOff X s'.mem m' ∧
        ∀ x, X x → s'.mem x = s.mem x := by
  induction h with
  | block hb =>
    intro hA m hm
    obtain ⟨m', e, a, k⟩ := execBlock_above hA hm hb
    exact ⟨m', .block e, a, k⟩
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
  | @call name _ _ _ _ _ _ hc _ hr ih =>
    intro hA m hm
    obtain ⟨r1, r2, r3, r4, -⟩ := call_eq hc
    obtain ⟨m', e, a, k⟩ := ih (hA.congr r1 r2 r3) (r4 ▸ hm)
    obtain rfl := ret_eq hr
    have ex := Exec.call (M := isa) (name := name) (call_withMem hc m) e (ret_withMem hr m m')
    exact ⟨m', ex, a, fun x hx => (k x hx).trans (by rw [r4])⟩
  | @frame i j _ s s₁ s₂ s' _ hp hb hq ih =>
    intro hA m hm
    obtain ⟨r₁, ⟨n, h16, hn, p₁⟩, W, hW, e₁, hp'⟩ := push_withMem (X := X) hp
    obtain ⟨n', -, -, hn', p₁', f₁, f, w₁, hsub, hl⟩ := push_any hp
    obtain rfl : n' = n := by
      rw [p₁] at p₁'
      have h₁ := toNat_sub_ofNat' hn
      have h₂ := s.sp.isLt
      have := congrArg BitVec.toNat p₁'
      rw [h₁] at this
      rw [toNat_sub_ofNat' hn'] at this
      omega_using [this, hn, hn']
    have hA₁ : Above X s₁ := ⟨fun r hr x hx => by
        rw [r₁, w₁] at hr
        simp only [List.mem_append, List.mem_cons] at hr
        rcases hr with hr | rfl | hr
        · exact hA.regions r (List.mem_append_left _ hr) x hx
        · exact hA.below hn x (hsub x hx)
        · exact hA.regions r (List.mem_append_right _ hr) x hx,
      fun x hx => by
        rw [p₁, toNat_sub_ofNat' hn]
        exact Nat.le_trans (Nat.sub_le _ _) (hA.sp x hx)⟩
    obtain ⟨m₂, e₂, a₂, k₂⟩ := ih hA₁ (by rw [e₁]; exact hW _ _ hm)
    obtain ⟨-, -, p₂⟩ := Exec.rdwr hb
    have hX : ∀ x, (Region.mk s₂.sp 16).Contains x 1 → ¬ X x := fun x hx => by
      refine hA.below hn x ?_
      rw [p₂, p₁] at hx
      simp only [Region.Contains] at hx ⊢
      omega_using [hx, h16]
    obtain ⟨m', e', a'⟩ := pop_withMem hq a₂ hX
    refine ⟨m', ?_, a', fun x hx => ?_⟩
    · have ex := Exec.frame (M := isa) (hp' m) e₂ ((pop_withMem_left _ _ _ _).trans e')
      have ha₁ : isa.addrs i (s.withMem m) = isa.addrs i s := addrs_withMem _ _ _
      have ha₂ : isa.addrs j (s₂.withMem m₂) = isa.addrs j s₂ := addrs_withMem _ _ _
      rwa [ha₁, ha₂] at ex
    · obtain ⟨r', hr', f'⟩ := pop_mem hq
      rw [w₁, List.head?_cons, Option.some.injEq] at hr'
      subst hr'
      rw [hl, p₁] at f'
      refine (f' x fun r hr hc => ?_).trans ((k₂ x hx).trans (f₁ x fun r hr hc => ?_))
      · simp only [List.mem_singleton] at hr; subst hr; exact hA.below hn x hc hx
      · simp only [List.mem_singleton] at hr; subst hr; exact hA.below hn x hc hx
  | @icall i _ _ next s _ _ _ _ hi hc _ hr ih =>
    intro hA m hm
    obtain ⟨r1, r2, r3, r4, -⟩ := call_eq hc
    obtain ⟨m', e, a, k⟩ := ih (hA.congr r1 r2 r3) (r4 ▸ hm)
    obtain rfl := ret_eq hr
    have ex := Exec.icall (M := isa) (next := next) ((icall_withMem _ _ m).trans hi) (call_withMem hc m) e
      (ret_withMem hr m m')
    have ha : isa.addrs i (s.withMem m) = isa.addrs i s := addrs_withMem _ _ _
    rw [ha] at ex
    exact ⟨m', ex, a, fun x hx => (k x hx).trans (by rw [r4])⟩
  | icallNext hi hn _ ih =>
    intro hA m hm
    obtain ⟨m', e, a⟩ := ih hA hm
    exact ⟨m', .icallNext ((icall_withMem _ _ m).trans hi) hn e, a⟩

end

/-! ## The run of a framed function -/

/-- The state `framed`'s code is verified from: the caller's `s`, with the
stack pointer below the frame record and the frame pointer at the caller's
stack pointer. The record is in none of its regions, and its memory does not
have it. -/
def inner (s : State) : State :=
  { s with sp := s.sp - 16
           gpr := fun r => if r = .s0 then s.sp else s.gpr r }

/-- The bytes of `framed`'s record, when it is called from `s`. -/
abbrev record (s : State) : Region := ⟨s.sp - 16, 16⟩

/-- The memory of `s` with `framed`'s record. -/
def withRecord (s : State) : Mem :=
  (s.mem.write (s.sp - 16 + 8) 8 (s.gpr .ra)).write (s.sp - 16) 8 (s.gpr .s0)

/-- What the code in `framed`'s frame may access of it: nothing. -/
abbrev noBytes (s : State) : Region := ⟨s.sp - 16 + 16, 0⟩

/-- The state `framed`'s push leaves, when it is called from `s`. -/
def recordPushed (s : State) : State :=
  { s with sp := s.sp - 16, mem := withRecord s, wr := noBytes s :: s.wr }

/-- The state `framed` returns in, called from `s`, when its code ends in `u`
from `inner s`, with the memory `m`. -/
def framedEnd (s u : State) (m : Mem) : State :=
  { u with
    gpr := fun r => if r = .ra then s.gpr .ra else if r = .s0 then s.gpr .s0 else u.gpr r
    sp := s.sp, rd := s.rd, wr := s.wr, mem := m
    unknowns := fun n => u.unknowns (n + 4) }

theorem withRecord_off (s : State) (x : Addr) (hx : ¬ (record s).Contains x 1) : withRecord s x = s.mem x := by
  simp only [withRecord, Mem.write]
  simp only [Region.Contains] at hx
  rw [ite_eq_right (by bv_omega), ite_eq_right (by bv_omega)]

theorem toNat_sub16 {a : Addr} (h : 16 ≤ a.toNat) : (a - 16).toNat = a.toNat - 16 := toNat_sub_ofNat' h

theorem sp_sub_add (sp : Addr) : sp - 16 + BitVec.ofNat 64 16 = sp := by bv_omega

theorem sp_sub_add16 (sp : Addr) : sp - 16 + 16 = sp := by bv_omega

/-- A run of `c` from `inner s` is a run of `framed c` from `s`, with the
addresses of the record around its trace, which returns with the caller's
`s0`, `ra` and stack pointer, every other register as `c` left it, and the
memory as `c` left it, but the record's bytes, which are lost. -/
theorem framed_run {c : Prog isa} {s u : State} {t : List Leak} (hsp : 16 ≤ s.sp.toNat)
    (hd : ∀ r ∈ s.rd ++ s.wr, (record s).Disjoint r) (he : Exec isa c (inner s) t u) :
    ∃ m, Exec isa (Impl.Frame.RISCV64.framed c) s
        ((addrs (.pushRa .s0) s).map .addr ++ t ++ (addrs (.popRa .s0) u).map .addr)
        (framedEnd s u m) ∧
      ∀ x, m x = if (record s).Contains x 1 then
        lose (withRecord s) (s.sp - 16) 16 u.unknowns x else u.mem x := by
  have hA : Above (fun x => (record s).Contains x 1) (inner s) := ⟨fun r hr x hx hX => hd r hr x hX hx, fun x hx => by
    change (s.sp - 16).toNat ≤ x.toNat
    simp only [Region.Contains] at hx
    have := s.sp.isLt
    bv_omega⟩
  obtain ⟨m, e, a, -⟩ := Exec.above he hA (m := withRecord s) fun x hx => (withRecord_off s x hx).symm
  -- The record is as the push stored it.
  have k : ∀ x, (record s).Contains x 1 → m x = withRecord s x :=
    (Exec.above e (hA.congr rfl rfl rfl) (m := withRecord s) fun _ _ => rfl).choose_spec.2.2
  obtain ⟨-, -, hs⟩ := Exec.rdwr he
  have hs' : u.sp = s.sp - 16 := hs
  have hpush : isa.push (.pushRa .s0) s = some (recordPushed s) := ite_eq_left hsp
  have hblk : Exec isa (.block [.addSp .s0 16]) (recordPushed s) []
      (((inner s).withMem (withRecord s)).withRegions s.rd (noBytes s :: s.wr)) :=
    .block (by
      simp only [execBlock, isa, exec, show (16 : Nat) < 2048 by decide, ite_true, Option.map_some,
        addrs, List.map_nil, List.append_nil, State.write, recordPushed, sp_sub_add]
      rfl)
  have hwid := Exec.widen e (rd := s.rd) (wr := noBytes s :: s.wr)
    (fun a n ⟨r, hr, hc⟩ => ⟨r, by
      simp only [inner, State.withMem_rd, State.withMem_wr, List.mem_append, List.mem_cons] at hr ⊢
      rcases hr with hr | hr
      · exact .inl hr
      · exact .inr (.inr hr), hc⟩)
    (fun a n ⟨r, hr, hc⟩ => ⟨r, List.mem_cons_of_mem _ hr, hc⟩)
  have hread₁ : m.read (s.sp - 16) 8 = s.gpr .s0 := by
    refine Mem.read_eq_of_bytes fun i hi => ?_
    rw [k _ (by simp only [Region.Contains]; bv_omega)]
    simp only [withRecord, Mem.write]
    rw [Mem.sub_ofNat_toNat _ (by omega_using [hi]), ite_eq_left hi]
  have hread₂ : m.read (s.sp - 16 + 8) 8 = s.gpr .ra := by
    refine Mem.read_eq_of_bytes fun i hi => ?_
    rw [k _ (by simp only [Region.Contains]; bv_omega)]
    simp only [withRecord, Mem.write]
    rw [ite_eq_right (by bv_omega), Mem.sub_ofNat_toNat _ (by omega_using [hi]), ite_eq_left hi]
  refine ⟨lose m (s.sp - 16) 16 u.unknowns, ?_, fun x => ?_⟩
  · have hpop : isa.pop (.popRa .s0) (recordPushed s)
        ((u.withMem m).withRegions s.rd (noBytes s :: s.wr)) =
        some (framedEnd s u (lose m (s.sp - 16) 16 u.unknowns)) := by
      simp only [isa, pop, State.withRegions, State.withMem, recordPushed, noBytes, hs', List.head?_cons,
        List.tail_cons, ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true, hread₁, hread₂,
        State.write, framedEnd, sp_sub_add16]
    have hex := Exec.frame hpush (Exec.seq hblk hwid) hpop
    exact hex
  · simp only [lose]
    by_cases hx : (record s).Contains x 1
    · have hx' : (x - (s.sp - 16)).toNat < 16 := hx
      simp only [hx, hx', ite_true, k x hx]
    · have hx' : ¬ (x - (s.sp - 16)).toNat < 16 := hx
      simp only [hx, hx', ite_false]
      exact (a x hx).symm

end VG.RISCV64
