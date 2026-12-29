module

public import VerifiedGarbage.Proof.Framework.X86_64.Framed
public import VerifiedGarbage.Proof.Framework.X86_64.FramedScrub
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubFns
public import VerifiedGarbage.Proof.Framework.X86_64.ForwardRegs
public import VerifiedGarbage.Proof.Framework.X86_64.SlotCalls
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Inline
import VerifiedGarbage.Proof.Framework.X86_64.Reduce

/-!
# A function with Go's frame record (x86-64)

`goFramed_scrubbedS`: code verified for a function, with `stack` bytes of
stack, is verified as `goFramed` runs it, with 16 more, under the same
conditions as `framed_scrubbedS`. `goFramed` is the frame Go's assembler
writes for a `TEXT` of 8 bytes that is not `NOFRAME`: `push rbp`,
`mov rbp, rsp`, `sub rsp, 8`, the code, `add rsp, 8`, `pop rbp`.

The code runs from the state `framed` runs it from, but with the flags
undefined (`sub rsp`), which a contract does not read (`GoAbi`). Where
`framed` restores `rbx`, `goFramed` leaves the registers as the code does,
and the flags as `add rsp, 8` sets them, from `rsp` alone.
-/

@[expose] public section

namespace VG.X86_64

open VG.Impl.Frame.X86_64 VG.Impl.Scrub.X86_64 VG.X86_64.Scrub VG.X86_64.Framed

namespace GoFramed

/-- The state after `push rbp; mov rbp, rsp; sub rsp, 8`, from which `goFramed c` runs `c`. -/
def goState (s : State) : State :=
  { ((recTop s).setFlags none none none none).setReg .rsp ((recTop s).gpr .rsp - BitVec.ofNat 64 8) with
    wr := ⟨(recTop s).gpr .rsp - BitVec.ofNat 64 8, 8⟩ :: (recTop s).wr }

theorem push_goState {s : State} (hn : 16 ≤ (s.gpr .rsp).toNat) :
    isa.push (.subRsp 8) (recTop s) = some (goState s) := by
  simp only [isa, push]
  refine ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by decide, by decide, ?_⟩)
  rw [recTop_gpr]; simp only [reduceCtorEq, ite_false, ite_true]; bv_omega

theorem goState_gpr (s : State) (q : Reg) :
    (goState s).gpr q = if q = .rsp then s.gpr .rsp - 8 - 8 else if q = .rbp then s.gpr .rsp - 8 else s.gpr q := by
  simp only [goState, State.setReg, State.setFlags]
  by_cases hs : q = .rsp
  · subst hs; simp only [ite_true, recTop_gpr, reduceCtorEq, ite_false]; rfl
  · simp only [hs, ite_false, recTop_gpr]

@[simp] theorem goState_rd (s : State) : (goState s).rd = s.rd := by
  simp [goState, recTop, State.setReg, State.setFlags]

theorem goState_wr (s : State) :
    (goState s).wr = ⟨s.gpr .rsp - 8 - 8, 8⟩ :: ⟨s.gpr .rsp - 8, 8⟩ :: s.wr := by
  simp only [goState, recTop_gpr, reduceCtorEq, ite_false, ite_true]
  simp [recTop, State.setReg]

theorem goState_mem (s : State) : (goState s).mem = s.mem.writeW (s.gpr .rsp - 8) (s.gpr .rbp) := by
  simp [goState, recTop, pushed, pushRegs, State.setReg, State.setFlags]

/-- Outside the record (and the return address), `goFramed`'s push leaves memory as it was. -/
theorem goState_mem_out (s : State) {x : Addr} (hx : ¬ (recRegion s).Contains x 1) :
    (goState s).mem x = s.mem x := by
  simp only [recRegion, Region.Contains] at hx
  rw [goState_mem]
  simp only [Mem.writeW, Mem.write]
  split
  · rename_i h1; exfalso; exact hx (by bv_omega)
  · rfl

/-- The state `goFramed c` runs `c` from, but with the memory and the regions of `s`. -/
def goInner (s : State) : State := ((goState s).withRegions s.rd s.wr).over (recRegion s) s.mem

theorem goInner_gpr (s : State) (q : Reg) :
    (goInner s).gpr q = if q = .rsp then s.gpr .rsp - 8 - 8 else if q = .rbp then s.gpr .rsp - 8 else s.gpr q :=
  goState_gpr s q

theorem goInner_gpr_inner (s : State) (q : Reg) : (goInner s).gpr q = (inner s).gpr q := by
  rw [goInner_gpr, inner_gpr]

@[simp] theorem goInner_rd (s : State) : (goInner s).rd = s.rd := rfl
@[simp] theorem goInner_wr (s : State) : (goInner s).wr = s.wr := rfl

theorem goInner_mem (s : State) : (goInner s).mem = s.mem := by
  funext x
  simp only [goInner, State.over_mem, overlay]
  split
  · rfl
  · rename_i hx; exact goState_mem_out s hx

theorem goInner_mxcsr (s : State) : (goInner s).mxcsr = s.mxcsr := by
  simp [goInner, goState, recTop, pushed, pushRegs, State.setReg, State.setFlags]

theorem goInner_syms (s : State) : (goInner s).syms = s.syms := by
  simp [goInner, goState, recTop, pushed, pushRegs, State.setReg, State.setFlags, State.withRegions]

theorem goInner_unknowns (s : State) : (goInner s).unknowns = s.unknowns := rfl

/-- `c`'s run from `goInner s`, in `goFramed`'s frames. -/
def wide (s u : State) : State := (u.over (recRegion s) (goState s).mem).withRegions (goState s).rd (goState s).wr

/-- The pop of `goFramed`'s 8 bytes (`add rsp, 8`), from the state `s₂` its code ends in. -/
def addPop (s₂ : State) : State :=
  { (addRspFlags s₂ 8).setReg .rsp (s₂.gpr .rsp + BitVec.ofNat 64 8) with
    wr := s₂.wr.tail, mem := lose s₂.mem (s₂.gpr .rsp) 8 s₂.unknowns,
    unknowns := fun n => s₂.unknowns (n + 8 / 4) }

theorem pop_addPop {s₁ s₂ : State} (hsp : s₂.gpr .rsp = s₁.gpr .rsp) (hw : s₂.wr = s₁.wr)
    (hh : s₁.wr.head? = some ⟨s₁.gpr .rsp, 8⟩) : isa.pop (.addRsp 8) s₁ s₂ = some (addPop s₂) := by
  simp only [isa, pop]
  exact ite_eq_left ⟨by decide, by decide, by decide, hsp, hw, hh⟩

theorem addPop_gpr (s₂ : State) (q : Reg) :
    (addPop s₂).gpr q = if q = .rsp then s₂.gpr .rsp + 8 else s₂.gpr q := by
  simp only [addPop, State.setReg, addRspFlags_gpr]; rfl

@[simp] theorem addPop_mem (s₂ : State) : (addPop s₂).mem = lose s₂.mem (s₂.gpr .rsp) 8 s₂.unknowns := rfl
@[simp] theorem addPop_unknowns (s₂ : State) : (addPop s₂).unknowns = fun n => s₂.unknowns (n + 8 / 4) := rfl

/-- The state `goFramed c` ends in, from the state `u` its code `c` ends in when it runs from `goInner s`. -/
def goEnd (s u : State) : State := popOne .rbp (addPop (wide s u))

/-- The trace of `goFramed c` from a state whose `rsp` is `sp`, of a run of `c` whose trace is `t`. -/
def goTrace (sp : Addr) (t : List Leak) : List Leak := [.addr (sp - 8)] ++ t ++ [.addr (sp - 8)]

theorem goInner_over (s : State) :
    (goInner s).over (recRegion s) (goState s).mem = (goState s).withRegions s.rd s.wr := by
  rw [goInner, State.over_over]
  exact State.over_self _

/-- A run of `c` from `goInner s` is one of `goFramed c` from `s`. -/
theorem go_run {c : Prog isa} {s : State} {t : List Leak} {u : State} (hn : 16 ≤ (s.gpr .rsp).toNat)
    (hc : SpSafe c) (hd : c.x86_64Depth < 2 ^ 64) (hC : Clear (recRegion s) s)
    (hB : (below (s.gpr .rsp - 8 - 8) c.x86_64Depth).Disjoint (recRegion s))
    (he : Exec isa c (goInner s) t u) (hsp : u.gpr .rsp = s.gpr .rsp - 8 - 8) :
    Exec isa (goFramed c) s (goTrace (s.gpr .rsp) t) (goEnd s u) := by
  have hp₁ : isa.push (.push [.rbp]) s = some (pushed [.rbp] s) :=
    push_pushed (by simp) (by simp) (by simp; omega)
  have hb : execBlock isa [.mov .rbp (.reg .rsp)] (pushed [.rbp] s) = some (recTop s, []) := rfl
  have hp₂ := push_goState hn
  have hbody : Exec isa c (goState s) t (wide s u) := by
    have e := Exec.over (hv := (goState s).mem) he hc hd hC (by rw [goInner_gpr]; exact hB)
    rw [goInner_over] at e
    have e2 := Exec.widen (rd := (goState s).rd) (wr := (goState s).wr) e
      (Covers.of_mem fun r hr => by
        simp only [State.withRegions_rd, State.withRegions_wr, List.mem_append] at hr
        simp only [goState_rd, goState_wr, List.mem_append, List.mem_cons]
        rcases hr with h | h <;> simp [h])
      (Covers.of_mem fun r hr => by
        simp only [State.withRegions_wr] at hr
        simp only [goState_wr, List.mem_cons]; simp [hr])
    rwa [State.withRegions_withRegions, State.withRegions_self] at e2
  have hrs : (goState s).gpr .rsp = s.gpr .rsp - 8 - 8 := by rw [goState_gpr]; simp
  have hq₂ : isa.pop (.addRsp 8) (goState s) (wide s u) = some (addPop (wide s u)) :=
    pop_addPop (by simp only [wide, State.withRegions_gpr, State.over_gpr, hsp, hrs]) rfl
      (by rw [goState_wr, hrs]; rfl)
  have hq₁ : isa.pop (.pop .rbp 1) (pushed [.rbp] s) (addPop (wide s u)) =
      some (popOne .rbp (addPop (wide s u))) := by
    refine pop_popOne (by decide) ?_ ?_ ?_
    · rw [addPop_gpr, pushed_rsp]
      simp only [ite_true, wide, State.withRegions_gpr, State.over_gpr, hsp, List.length_singleton]
      bv_omega
    · simp only [addPop, pushed_wr, wide, State.withRegions_wr, goState_wr, List.tail_cons,
        List.length_singleton]
      rfl
    · rw [pushed_wr, pushed_rsp]; rfl
  have e := Exec.frame hp₁ (Exec.seq (Exec.block hb) (Exec.frame hp₂ hbody hq₂)) hq₁
  have ht : goTrace (s.gpr .rsp) t = (isa.addrs (.push [.rbp]) s).map Leak.addr ++
      ([] ++ ((isa.addrs (.subRsp 8) (recTop s)).map Leak.addr ++ t ++
        (isa.addrs (.addRsp 8) (wide s u)).map Leak.addr)) ++
      (isa.addrs (.pop .rbp 1) (addPop (wide s u))).map Leak.addr := by
    simp only [goTrace, reduceAddrs, List.length_singleton, List.range_one, List.map_cons, List.map_nil,
      addPop_gpr, wide, State.withRegions_gpr, State.over_gpr, ite_true, List.nil_append, List.append_nil]
    simp only [List.cons_append, List.nil_append, List.cons.injEq, Leak.addr.injEq]
    refine ⟨by simp, ?_⟩
    simp only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero, List.cons.injEq, Leak.addr.injEq,
      and_true, List.append_cancel_left_eq, hsp]
    bv_omega
  rw [ht]; exact e

/-! ### What `goFramed c` returns -/

theorem wide_gpr (s u : State) : (wide s u).gpr = u.gpr := rfl

theorem goEnd_mxcsr (s u : State) : (goEnd s u).mxcsr = u.mxcsr := rfl

theorem goEnd_rd (s u : State) : (goEnd s u).rd = s.rd := by
  simp [goEnd, addPop, wide, popOne, popReg, State.setReg, State.withRegions]

theorem goEnd_wr (s u : State) : (goEnd s u).wr = s.wr := by
  simp [goEnd, addPop, wide, goState_wr]

theorem goEnd_unknowns (s u : State) : (goEnd s u).unknowns = fun n => u.unknowns (n + 2 * 1 + 8 / 4) := by
  simp [goEnd, wide, addPop, popOne, State.withRegions]

/-- The flags `goFramed c` returns with: those `add rsp, 8` sets. -/
theorem goEnd_flags (s u : State) :
    (goEnd s u).cf = (addRspFlags u 8).cf ∧ (goEnd s u).zf = (addRspFlags u 8).zf ∧
      (goEnd s u).sf = (addRspFlags u 8).sf ∧ (goEnd s u).of = (addRspFlags u 8).of :=
  addRspFlags_congr (s := wide s u) (t := u) rfl 8

theorem addRspFlags_defined (s : State) (b : Nat) : FlagsDefined (addRspFlags s b) := by
  simp only [FlagsDefined, addRspFlags, State.setFlags]
  exact ⟨Option.some_ne_none _, Option.some_ne_none _, Option.some_ne_none _, Option.some_ne_none _⟩

theorem goEnd_defined (s u : State) : FlagsDefined (goEnd s u) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := goEnd_flags s u
  obtain ⟨d₁, d₂, d₃, d₄⟩ := addRspFlags_defined u 8
  exact ⟨h₁ ▸ d₁, h₂ ▸ d₂, h₃ ▸ d₃, h₄ ▸ d₄⟩

/-- Outside the record and the return address, `goFramed c` leaves memory as `c` does. -/
theorem goEnd_mem_out (s u : State) (hsp : u.gpr .rsp = s.gpr .rsp - 8 - 8) {x : Addr}
    (hx : ¬ (recRegion s).Contains x 1) : (goEnd s u).mem x = u.mem x := by
  have hx' := hx
  simp only [recRegion, Region.Contains] at hx
  simp only [goEnd, popOne_mem, addPop_gpr, addPop_mem, ite_true, wide, State.withRegions_mem,
    State.withRegions_gpr, State.over_mem, State.over_gpr, hsp]
  rw [lose_out (by bv_omega), lose_out (by bv_omega)]
  simp only [overlay, hx', ite_false]

theorem goEnd_gpr (s u : State) (hsp : u.gpr .rsp = s.gpr .rsp - 8 - 8) (q : Reg) :
    (goEnd s u).gpr q = if q = .rsp then s.gpr .rsp else if q = .rbp then s.gpr .rbp else u.gpr q := by
  simp only [goEnd, popOne_gpr, addPop_gpr, addPop_mem, ite_true, wide, State.withRegions_mem,
    State.withRegions_gpr, State.over_mem, State.over_gpr, hsp]
  have hbp : (goState s).mem.readW (s.gpr .rsp - 8) 64 = s.gpr .rbp := by
    rw [goState_mem, Mem.readW_writeW_self64]
  by_cases h₁ : q = .rsp
  · subst h₁; simp only [ite_true]; bv_omega
  · by_cases h₂ : q = .rbp
    · subst h₂
      simp only [h₁, ite_true, ite_false]
      rw [Mem.readW_congr (m' := overlay (recRegion s) (goState s).mem u.mem) fun i hi => lose_out (by
        simp at hi; bv_omega)]
      rw [overlay_readW_in fun i hi => by simp at hi; simp only [recRegion, Region.Contains]; bv_omega]
      rw [show s.gpr .rsp - 8 - 8 + 8 = s.gpr .rsp - 8 by bv_omega, hbp]
    · simp only [h₁, h₂, ite_false]

/-- `goFramed c` returns to the return address the caller pushed. -/
theorem goEnd_ret (s u : State) (hsp : u.gpr .rsp = s.gpr .rsp - 8 - 8) :
    (goEnd s u).mem.readW (s.gpr .rsp) 64 = s.mem.readW (s.gpr .rsp) 64 := by
  simp only [goEnd, popOne_mem, addPop_gpr, addPop_mem, ite_true, wide, State.withRegions_mem,
    State.withRegions_gpr, State.over_mem, State.over_gpr, hsp]
  rw [Mem.readW_congr (m' := overlay (recRegion s) (goState s).mem u.mem) fun i hi => by
    simp at hi
    rw [lose_out (by bv_omega), lose_out (by bv_omega)]]
  rw [overlay_readW_in fun i hi => by simp at hi; simp only [recRegion, Region.Contains]; bv_omega,
    goState_mem, Mem.readW_writeW_sep (fun x h₁ h₂ => by simp at h₁ h₂; bv_omega) (by decide)]

/-! ### What `goFramed c` leaves behind -/

/-- Two states that agree outside their regions, and on `rsp`, give states
`goFramed c`'s code runs from that agree there too. -/
theorem Outside.goInner {s₁ s₂ : State} (h : Outside 0 s₁ s₂) : Outside 0 (goInner s₁) (goInner s₂) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆⟩ := h
  have hsp := h₃ .rsp (by decide)
  have hf : ∀ s, (GoFramed.goInner s).cf = none ∧ (GoFramed.goInner s).zf = none ∧
      (GoFramed.goInner s).sf = none ∧ (GoFramed.goInner s).of = none :=
    fun _ => ⟨rfl, rfl, rfl, rfl⟩
  have hx : ∀ s, (GoFramed.goInner s).xmm = s.xmm ∧ (GoFramed.goInner s).ymmHi = s.ymmHi ∧
      (GoFramed.goInner s).zmmHi = s.zmmHi ∧ (GoFramed.goInner s).ymmH = s.ymmH ∧
      (GoFramed.goInner s).zmmHiH = s.zmmHiH ∧ (GoFramed.goInner s).kreg = s.kreg :=
    fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨h₁, h₂, fun r hr => ?_, ?_, by rw [(hf _).1, (hf _).1], by rw [(hf _).2.1, (hf _).2.1],
    by rw [(hf _).2.2.1, (hf _).2.2.1], by rw [(hf _).2.2.2, (hf _).2.2.2],
    by rw [(hx _).1, (hx _).1]; exact h₉, by rw [(hx _).2.1, (hx _).2.1]; exact h₁₀,
    by rw [(hx _).2.2.1, (hx _).2.2.1]; exact h₁₁, by rw [(hx _).2.2.2.1, (hx _).2.2.2.1]; exact h₁₂,
    by rw [(hx _).2.2.2.2.1, (hx _).2.2.2.2.1]; exact h₁₃,
    by rw [goInner_mxcsr, goInner_mxcsr]; exact h₁₄, by rw [(hx _).2.2.2.2.2, (hx _).2.2.2.2.2]; exact h₁₅,
    fun x hx => ?_⟩
  · rw [goInner_gpr, goInner_gpr, hsp, h₃ r hr]
  · rw [goInner_gpr, goInner_gpr]; simpa using h₄
  · rw [goInner_mem, goInner_mem]; exact h₁₆ x hx

/-- What `goFramed c` leaves in memory is a function of what its code leaves,
of what was in the record and the return address, and of the unknowns. -/
theorem goEnd_mem_eq {s₁ s₂ u₁ u₂ : State} (hsp₁ : u₁.gpr .rsp = s₁.gpr .rsp - 8 - 8)
    (hsp₂ : u₂.gpr .rsp = s₂.gpr .rsp - 8 - 8) (hrsp : s₁.gpr .rsp = s₂.gpr .rsp)
    (hun : u₁.unknowns = u₂.unknowns) {x : Addr}
    (hW : overlay (recRegion s₁) (goState s₁).mem u₁.mem x = overlay (recRegion s₂) (goState s₂).mem u₂.mem x) :
    (goEnd s₁ u₁).mem x = (goEnd s₂ u₂).mem x := by
  have hw : ∀ (s : State) rd wr, (s.withRegions rd wr).unknowns = s.unknowns := fun _ _ _ => rfl
  simp only [goEnd, popOne_mem, addPop_gpr, addPop_mem, ite_true, wide, State.withRegions_mem,
    State.withRegions_gpr, State.over_mem, State.over_gpr, hsp₁, hsp₂, hrsp, lose]
  simp only [addPop_unknowns, hw, State.over_unknowns, hun, hW]

end GoFramed

open GoFramed

/-- A calling convention of which Go's frame record changes nothing but the
stack and the flags: what `goFramed` needs of it, as `FrameAbi` is what
`framed` needs. -/
structure GoAbi (A : Abi isa) : Prop extends ScrubAbi A where
  wfIn : ∀ ws n s, ws.length ≤ 6 → A.wf ws (n + 16) s → A.wf ws n (goInner s)
  pubIn : ∀ s₁ s₂, A.pub s₁ s₂ → A.pub (goInner s₁) (goInner s₂)
  rdIn : ∀ s, A.rd (goInner s) = A.rd s
  mono : ∀ ws n N s, ws.length ≤ 6 → n ≤ N → A.wf ws N s → A.wf ws n s

theorem abi_args_goInner {ws : List Nat} (hk : ws.length ≤ 6) {f : State → List (BitVec 64)}
    (h : abi.args ws = some f) (s : State) : f (goInner s) = f s := by
  simp only [abi, show ws.length ≤ argRegs.length from hk, ite_true, Option.some.injEq] at h
  subst h
  dsimp only
  refine List.map_congr_left fun q hq => ?_
  have h₁ : q ≠ .rsp := by rintro rfl; exact absurd (List.mem_of_mem_take hq) (by decide)
  have h₂ : q ≠ .rbp := by rintro rfl; exact absurd (List.mem_of_mem_take hq) (by decide)
  simp only [goInner_gpr, h₁, h₂, ite_false]

theorem abi_wf_goInner {ws : List Nat} {n : Nat} {s : State} (hk : ws.length ≤ 6) (h : abi.wf ws (n + 16) s) :
    abi.wf ws n (goInner s) := by
  simp only [abi, show ws.length ≤ argRegs.length from hk, ite_true] at h ⊢
  have h' : n + 16 ≤ (s.gpr .rsp).toNat := h
  cases n with
  | zero => trivial
  | succ n =>
    change n + 1 ≤ ((goInner s).gpr .rsp).toNat
    rw [goInner_gpr]; simp only [ite_true]; bv_omega

/-- The memory the code in the frame must leave alone is within what the
caller's must. -/
theorem reserved_goInner {n : Nat} {s : State} {r : Region}
    (h : ∀ q ∈ abi.reserved (n + 16) s, q.Disjoint r) : ∀ q ∈ abi.reserved n (goInner s), q.Disjoint r := by
  have hb : (below (s.gpr .rsp) (n + 16)).Disjoint r :=
    h _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  have hi : (goInner s).gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 16 := by rw [goInner_gpr]; simp; bv_omega
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · refine hb.sub_left ?_
    rw [hi]; exact Offset.sub_below _ (by omega) (by omega)
  · cases n with
    | zero => cases hq
    | succ n =>
      rw [List.mem_singleton.mp hq]
      refine hb.sub_left ?_
      show Region.Sub ⟨(goInner s).gpr .rsp - BitVec.ofNat 64 (n + 1), n + 1⟩ _
      rw [hi, BitVec.sub_sub, BitVec.ofNat_add_ofNat]
      exact Offset.sub_below _ (by omega) (by omega)

theorem GoAbi.plain : GoAbi abi :=
  { ScrubAbi.plain with
    wfIn := fun _ _ _ hk h => abi_wf_goInner hk h
    pubIn := fun _ _ h => ⟨by show _ = _; rw [goInner_gpr, goInner_gpr]; simp only [ite_true, h.1],
      by rw [goInner_mxcsr, goInner_mxcsr]; exact h.2⟩
    rdIn := fun _ => rfl
    mono := fun _ _ _ _ hk hn h => abi_wf_mono hk hn h }

section
variable {A : Abi isa} {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
  {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
  {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}

theorem GoAbi.argsIn (hA : GoAbi A) {ws : List Nat} (hk : ws.length ≤ 6) {f : State → List (BitVec 64)}
    (h : A.args ws = some f) (s : State) : f (goInner s) = f s :=
  abi_args_goInner hk (by rw [← hA.args ws]; exact h) s

theorem GoAbi.memIn (hA : GoAbi A) (s : State) : A.mem (goInner s) = A.mem s := by
  rw [hA.mem, hA.mem, goInner_mem]

theorem GoAbi.consts (cs : List (String × List (BitVec 64))) : GoAbi (abi.withConsts cs) := by
  cases cs with
  | nil => exact GoAbi.plain
  | cons c cs =>
    exact { ScrubAbi.consts (c :: cs) with
      wfIn := fun ws n s hk h => by
        obtain ⟨hw, hdrop, hheld, hdis, hal⟩ := h
        have hroom : n + 16 ≤ (s.gpr .rsp).toNat := by
          have := abi_wf_stack hw
          rcases this with h | h
          · omega
          · exact h
        refine ⟨abi_wf_goInner hk hw, ?_, ?_, fun t ht => ?_, ?_⟩
        · show (s.rd).drop _ = Abi.constRegions ((goInner s).syms) _
          rw [goInner_syms]; exact hdrop
        · show Abi.constsHeld (goInner s).mem ((goInner s).syms) _
          rw [goInner_syms, goInner_mem]; exact hheld
        · change t ∈ Abi.constRegions ((goInner s).syms) _ at ht
          rw [goInner_syms] at ht
          obtain ⟨h₁, h₂, h₃⟩ := hdis t ht
          exact ⟨h₁, h₂, fun q hq => (reserved_goInner (fun y hy => (h₃ y hy).symm) q hq).symm⟩
        · show ∀ t ∈ Abi.constRegions ((goInner s).syms) _, _
          rw [goInner_syms]; exact hal
      pubIn := fun s₁ s₂ h => ⟨GoAbi.plain.pubIn _ _ h.1, fun c hc => by
        show (goInner s₁).syms _ = (goInner s₂).syms _
        rw [goInner_syms, goInner_syms]; exact h.2 c hc⟩
      rdIn := fun _ => rfl
      mono := fun ws n N s hk hn h => by
        obtain ⟨hw, hdrop, hheld, hdis, hal⟩ := h
        refine ⟨abi_wf_mono hk hn hw, hdrop, hheld, fun t ht => ?_, hal⟩
        obtain ⟨h₁, h₂, h₃⟩ := hdis t ht
        exact ⟨h₁, h₂, fun q hq =>
          (reserved_mono hn (abi_wf_stack hw) (fun y hy => (h₃ y hy).symm) q hq).symm⟩ }

theorem GoAbi.tables {A : Abi isa} (hA : GoAbi A) (sig : Sig) (hk : (sig.words 64).length ≤ 6)
    (ts : List (String × List FnTable)) : GoAbi (A.withTables sig ts) := by
  cases ts with
  | nil => exact hA
  | cons t ts =>
    have hk' : ((sig.words A.ptrBits).map (·.bits A.ptrBits)).length ≤ 6 := by
      rw [List.length_map, hA.ptrBits]; exact hk
    have hw : ∀ (s : State) (T : FnTable), T.words isa (goInner s) = T.words isa s := fun s T => by
      simp only [FnTable.words, goInner_syms]
    exact { ScrubAbi.tables hA.toScrubAbi sig (t :: ts) with
      wfIn := fun ws n s hkw h => by
        obtain ⟨h₁, h₂, h₃⟩ := h
        refine ⟨hA.wfIn _ _ _ hkw h₁, ?_, ?_⟩
        · cases e : A.args ws with
          | none => rw [e] at h₂; exact h₂
          | some f =>
            simp only [e] at h₂ ⊢
            simpa only [hA.argsIn hkw e, hA.memIn, hw] using h₂
        · show List.Pairwise (fun f g => f ≠ g → (goInner s).syms f ≠ (goInner s).syms g) _
          rw [goInner_syms]; exact h₃
      pubIn := fun s₁ s₂ hp => by
        obtain ⟨h₁, h₂, h₃⟩ := hp
        refine ⟨hA.pubIn _ _ h₁, fun f hf => ?_, ?_⟩
        · show (goInner s₁).syms f = (goInner s₂).syms f
          rw [goInner_syms, goInner_syms]; exact h₂ f hf
        · cases e : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) with
          | none => rw [e] at h₃; exact h₃
          | some f =>
            simp only [e] at h₃ ⊢
            simpa only [hA.argsIn hk' e, hA.memIn, hw] using h₃
      rdIn := hA.rdIn
      mono := fun ws n N s hkw hn h => ⟨hA.mono ws n N s hkw hn h.1, h.2⟩ }

/-- The calling convention of every x86-64 artifact whose arguments are all in
registers. -/
theorem GoAbi.of (cs : List (String × List (BitVec 64))) (sig : Sig) (hk : (sig.words 64).length ≤ 6)
    (ts : List (String × List FnTable)) : GoAbi ((abi.withConsts cs).withTables sig ts) :=
  (GoAbi.consts cs).tables sig hk ts

/-- What the precondition with 16 more bytes of stack gives: room for the
record, apart from every region, and the precondition of the code it
surrounds. -/
theorem GoAbi.contractPre (hA : GoAbi A) (hk : (sig.words A.ptrBits).length ≤ 6) {s : State}
    (hs : (sig.contract A pre post wa (stack + 16) leak).pre s) :
    stack + 16 ≤ (s.gpr .rsp).toNat ∧ Clear (recRegion s) s ∧
      (sig.contract A pre post wa stack leak).pre (goInner s) := by
  obtain ⟨hst, hcl⟩ := contract_pre_scrub hA.toScrubAbi hs
  have hroom : stack + 16 ≤ (s.gpr .rsp).toNat := by
    rcases hst with h | h
    · omega
    · exact h
  have hk' : ((sig.words A.ptrBits).map (·.bits A.ptrBits)).length ≤ 6 := by rwa [List.length_map]
  refine ⟨hroom, fun r hr => ?_, ?_⟩
  · obtain ⟨h₁, h₂⟩ := hcl r hr
    have h₂ := h₂ (by omega)
    intro a ha hR
    simp only [recRegion, Region.Contains] at hR
    by_cases hlo : (a - (s.gpr .rsp - 8 - 8)).toNat < 16
    · exact h₂ a (by simp only [Region.Contains]; bv_omega) ha
    · exact h₁ a (by simp only [Region.Contains]; bv_omega) ha
  · simp only [Sig.contract] at hs ⊢
    cases e : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) with
    | none => rw [e] at hs; exact hs.elim
    | some f =>
      simp only [e, hA.argArea, abi_argArea_nil hk', List.map_nil, List.append_nil] at hs ⊢
      obtain ⟨hwf, hrd, hwr, hpw, hres, hnw, hpr⟩ := hs
      simp only [hA.argsIn hk' e, hA.memIn, hA.rdIn, hA.wr, goInner_wr]
      rw [hA.wr] at hwr
      rw [hA.reserved] at hres ⊢
      exact ⟨hA.wfIn _ _ _ hk' hwf, hrd, hwr, hpw,
        fun q hq a ha => reserved_goInner (fun y hy => hres y hy a ha) q hq, hnw, hpr⟩

/-- The public data with 16 more bytes of stack are public for the code the
record surrounds. -/
theorem GoAbi.contractPub (hA : GoAbi A) (hk : (sig.words A.ptrBits).length ≤ 6) {s₁ s₂ : State}
    (hp : (sig.contract A pre post wa (stack + 16) leak).pub s₁ s₂) :
    s₁.gpr .rsp = s₂.gpr .rsp ∧ (sig.contract A pre post wa stack leak).pub (goInner s₁) (goInner s₂) := by
  refine ⟨contract_pub_rsp hA.toScrubAbi hp, ?_⟩
  have hk' : ((sig.words A.ptrBits).map (·.bits A.ptrBits)).length ≤ 6 := by rwa [List.length_map]
  simp only [Sig.contract] at hp ⊢
  cases e : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) with
  | none => rw [e] at hp; exact hp.elim
  | some f =>
    simp only [e] at hp ⊢
    simp only [hA.argsIn hk' e, hA.memIn]
    obtain ⟨h₁, h₂⟩ := hp
    cases leak with
    | none => exact ⟨hA.pubIn _ _ h₁, h₂⟩
    | some g => exact ⟨⟨hA.pubIn _ _ h₁.1, h₁.2⟩, h₂⟩

/-- The postcondition does not depend on the stack, nor on what the record
changes of the entry state. -/
theorem GoAbi.contractPost (hA : GoAbi A) (hk : (sig.words A.ptrBits).length ≤ 6) {s u : State} {n N : Nat} :
    (sig.contract A pre post wa n leak).post (goInner s) u ↔ (sig.contract A pre post wa N leak).post s u := by
  have hk' : ((sig.words A.ptrBits).map (·.bits A.ptrBits)).length ≤ 6 := by rwa [List.length_map]
  simp only [Sig.contract]
  cases e : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) with
  | none => exact Iff.rfl
  | some f => simp only [hA.argsIn hk' e, hA.memIn]

/-- A state that meets the contract with some stack meets it with less. -/
theorem GoAbi.preMono (hA : GoAbi A) (hk : (sig.words A.ptrBits).length ≤ 6) {n N : Nat} (hn : n ≤ N)
    {s : State} (hs : (sig.contract A pre post wa N leak).pre s) : (sig.contract A pre post wa n leak).pre s := by
  have hk' : ((sig.words A.ptrBits).map (·.bits A.ptrBits)).length ≤ 6 := by rwa [List.length_map]
  have hst := (contract_pre_scrub hA.toScrubAbi hs).1
  simp only [Sig.contract] at hs ⊢
  cases e : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) with
  | none => rw [e] at hs; exact hs.elim
  | some f =>
    simp only [e] at hs ⊢
    obtain ⟨hwf, hrd, hwr, hpw, hres, hnw, hpr⟩ := hs
    rw [hA.reserved] at hres ⊢
    exact ⟨hA.mono _ _ _ _ hk' hn hwf, hrd, hwr, hpw,
      fun q hq a ha => reserved_mono hn hst (fun y hy => hres y hy a ha) q hq, hnw, hpr⟩

end

/-- What `goFramed c` preserves of the caller's, from what `c` does of the
state it runs from. -/
theorem goFramed_abi (s u : State) (ha : abiPreserved (goInner s) u) : abiPreserved s (goEnd s u) := by
  have hsp : u.gpr .rsp = s.gpr .rsp - 8 - 8 := by rw [ha.1 .rsp (by decide), goInner_gpr]; simp
  refine ⟨fun r hr => ?_, goEnd_ret s u hsp, by rw [goEnd_mxcsr, ha.2.2, goInner_mxcsr]⟩
  rw [goEnd_gpr s u hsp]
  by_cases h₁ : r = .rsp
  · subst h₁; simp
  by_cases h₂ : r = .rbp
  · subst h₂; simp
  simp only [h₁, h₂, ite_false]
  rw [ha.1 r hr, goInner_gpr]; simp [h₁, h₂]

section
variable {A : Abi isa} {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
  {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
  {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}

/-- What `goFramed c` does from a state that meets the contract with the
record's 16 bytes, for code `c` verified without them. -/
theorem go_runs {c : Prog isa} (hA : GoAbi A) (h : Verified target c (sig.contract A pre post wa stack leak))
    (hk : (sig.words A.ptrBits).length ≤ 6) (hc : SpSafe c) (hd : c.x86_64Depth ≤ stack)
    (h64 : stack + 24 ≤ 2 ^ 64) {s : State} (hs : (sig.contract A pre post wa (stack + 16) leak).pre s) :
    ∃ t u, Exec isa c (goInner s) t u ∧ abiPreserved (goInner s) u ∧
      (sig.contract A pre post wa stack leak).post (goInner s) u ∧ u.gpr .rsp = s.gpr .rsp - 8 - 8 ∧
      Exec isa (goFramed c) s (goTrace (s.gpr .rsp) t) (goEnd s u) := by
  obtain ⟨hroom, hC, h₃⟩ := hA.contractPre hk hs
  obtain ⟨t, u, he, ha, hq⟩ := h.1 _ h₃
  have hsp : u.gpr .rsp = s.gpr .rsp - 8 - 8 := by
    rw [(show abiPreserved (goInner s) u from ha).1 .rsp (by decide), goInner_gpr]; simp
  have hlt := (s.gpr .rsp).isLt
  refine ⟨t, u, he, ha, hq, hsp, go_run (by omega) hc (by omega) hC ?_ he hsp⟩
  have hR : recRegion s =
      ⟨(s.gpr .rsp - 8 - 8 - BitVec.ofNat 64 c.x86_64Depth) + BitVec.ofNat 64 c.x86_64Depth, 24⟩ := by
    rw [BitVec.sub_add_cancel]; rfl
  rw [hR]; exact Offset.base_disjoint _ (Nat.le_refl _) (by omega)

/-- Code verified for a function whose arguments are all in registers and
whose postcondition reads the memory on return only within its buffers meets
its contract in constant time in a frame that holds its record, with 16 more
bytes of stack. -/
theorem Verified.goFramed {c : Prog isa} (hA : GoAbi A)
    (h : Verified target c (sig.contract A pre post wa stack leak)) (hk : (sig.words A.ptrBits).length ≤ 6)
    (hc : SpSafe c) (hd : c.x86_64Depth ≤ stack) {rb : Nat}
    (hpost : PostOut (sig.contract A pre post wa stack leak) rb)
    (hsat : ∃ s, (sig.contract A pre post wa (stack + 16) leak).pre s) (h64 : stack + 24 ≤ 2 ^ 64 := by decide) :
    Verified target (goFramed c) (sig.contract A pre post wa (stack + 16) leak) := by
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, hsat⟩
  · obtain ⟨t, u, -, ha, hq, hsp, e⟩ := go_runs hA h hk hc hd h64 hs
    obtain ⟨-, hC, hs'⟩ := hA.contractPre hk hs
    refine ⟨_, _, e, goFramed_abi s u ha, (hA.contractPost hk).mp (hpost _ _ _ hs' hq
      (fun x ⟨r, hr, hx⟩ => goEnd_mem_out s u hsp (hC r hr x hx)) ?_)⟩
    rw [goEnd_gpr s u hsp]; simp
  · obtain ⟨u₁, v₁, f₁, -, -, -, x₁⟩ := go_runs hA h hk hc hd h64 h₁
    obtain ⟨u₂, v₂, f₂, -, -, -, x₂⟩ := go_runs hA h hk hc hd h64 h₂
    obtain ⟨hsp, hp'⟩ := hA.contractPub hk hp
    rw [(Exec.det e₁ x₁).1, (Exec.det e₂ x₂).1,
      h.2.1 _ _ _ _ _ _ (hA.contractPre hk h₁).2.2 (hA.contractPre hk h₂).2.2 hp' f₁ f₂, hsp]


/-- `Verified.goFramed` of code with its cleanup, which also returns without
secret residue, and keeps a frame record that a profiler can follow. -/
theorem goFramed_scrubbedS {c : Prog isa} {rb : Nat} (hA : GoAbi A)
    (h : VerifiedScrubbed target c (sig.contract A pre post wa stack leak) rb)
    (hcs : ∀ s₁ s₂, A.pub s₁ s₂ → ∀ n ∈ UpperLock.inames c, s₁.syms n = s₂.syms n)
    (hk : (sig.words A.ptrBits).length ≤ 6) (hc : SpSafe c) (hd : c.x86_64Depth ≤ stack)
    (hpost : PostOut (sig.contract A pre post wa stack leak) rb)
    (hsat : ∃ s, (sig.contract A pre post wa (stack + 16) leak).pre s) (h64 : stack + 24 ≤ 2 ^ 64 := by decide) :
    VerifiedScrubbed target (goFramed c) (sig.contract A pre post wa (stack + 16) leak) rb := by
  obtain ⟨hv, hres, -, hfp⟩ := h
  have hV := Verified.goFramed hA hv hk hc hd hpost hsat h64
  refine ⟨hV, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp ho hu e₁ e₂ => ?_, fun ty _ h => (by cases ty <;> cases h),
    fpSafe_of_verified hV ?_⟩
  · obtain ⟨u₁, v₁, f₁, -, -, hsp₁, x₁⟩ := go_runs hA hv hk hc hd h64 h₁
    obtain ⟨u₂, v₂, f₂, -, -, hsp₂, x₂⟩ := go_runs hA hv hk hc hd h64 h₂
    obtain ⟨hsp, hp'⟩ := hA.contractPub hk hp
    have p₁ := (hA.contractPre hk h₁).2.2
    have p₂ := (hA.contractPre hk h₂).2.2
    have hu' : (goInner s₁).unknowns = (goInner s₂).unknowns := by rw [goInner_unknowns, goInner_unknowns, hu]
    obtain rfl := hv.2.1 _ _ _ _ _ _ p₁ p₂ hp' f₁ f₂
    have hun := (Exec.unknowns_agree f₁ [] [] f₂ hc
      (fun n hn => by rw [goInner_syms, goInner_syms]; exact hcs s₁ s₂ (contract_pub hp) n hn)
      (by rw [goInner_gpr, goInner_gpr, hsp]) hu' rfl).2
    obtain ⟨⟨-, -, r₃, r₄, -, -, -, -, r₉, r₁₀, r₁₁, r₁₂, r₁₃, r₁₄, r₁₅, r₁₆⟩, -⟩ :=
      hres _ _ _ _ _ _ p₁ p₂ hp' (Outside.goInner ho) hu' f₁ f₂
    rw [(Exec.det e₁ x₁).2, (Exec.det e₂ x₂).2]
    have hg := ho.2.2.1
    obtain ⟨c₁, z₁, n₁, o₁⟩ := goEnd_flags s₁ v₁
    obtain ⟨c₂, z₂, n₂, o₂⟩ := goEnd_flags s₂ v₂
    obtain ⟨cf, zf, sf, of⟩ := addRspFlags_congr (s := v₁) (t := v₂) (by rw [hsp₁, hsp₂, hsp]) 8
    refine ⟨⟨by rw [goEnd_rd, goEnd_rd]; exact ho.1, by rw [goEnd_wr, goEnd_wr]; exact ho.2.1,
      fun r hr => ?_, ?_, by rw [c₁, c₂, cf], by rw [z₁, z₂, zf], by rw [n₁, n₂, sf], by rw [o₁, o₂, of],
      r₉, r₁₀, r₁₁, r₁₂, r₁₃, by rw [goEnd_mxcsr, goEnd_mxcsr]; exact r₁₄, r₁₅, fun x hx => ?_⟩,
      goEnd_defined _ _⟩
    · rw [goEnd_gpr _ _ hsp₁, goEnd_gpr _ _ hsp₂]
      by_cases h₁ : r = .rsp
      · subst h₁; simp only [ite_true]; exact hg _ (by decide)
      by_cases h₂ : r = .rbp
      · subst h₂; simp only [ite_true, reduceCtorEq, ite_false]; exact hg _ (by decide)
      simp only [h₁, h₂, ite_false]; exact r₃ r hr
    · rw [goEnd_gpr _ _ hsp₁, goEnd_gpr _ _ hsp₂]; simpa using r₄
    · rw [goEnd_rd, goEnd_wr] at hx
      have hR : recRegion s₂ = recRegion s₁ := by simp only [recRegion, hsp]
      by_cases hin : (recRegion s₁).Contains x 1
      · refine goEnd_mem_eq hsp₁ hsp₂ hsp hun ?_
        simp only [overlay, hR, hin, ite_true]
        rw [goState_mem, goState_mem, hg .rsp (by decide), hg .rbp (by decide)]
        simp only [Mem.writeW, Mem.write, ho.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x hx]
      · rw [goEnd_mem_out _ _ hsp₁ hin, goEnd_mem_out _ _ hsp₂ (by rwa [hR])]
        refine r₁₆ x fun r hr => hx r ?_
        rw [(Exec.rdwr f₁).1, (Exec.rdwr f₁).2] at hr; exact hr
  · simp only [goFramed, Code.fpSafe]
    exact ⟨trivial, trivial, fun h => absurd h (by decide), ⟨⟨by simp only [ite_true],
      fun _ h => absurd h List.not_mem_nil⟩, trivial, trivial, fun _ => ⟨keepsFp_of rfl, keepsFp_of rfl⟩,
      hfp.sets⟩⟩

/-- `goFramed_scrubbedS` for code that calls nothing indirectly. -/
theorem goFramed_scrubbed {c : Prog isa} {rb : Nat} (hA : GoAbi A)
    (h : VerifiedScrubbed target c (sig.contract A pre post wa stack leak) rb)
    (hi : UpperLock.inames c = []) (hk : (sig.words A.ptrBits).length ≤ 6) (hc : SpSafe c)
    (hd : c.x86_64Depth ≤ stack) (hpost : PostOut (sig.contract A pre post wa stack leak) rb)
    (hsat : ∃ s, (sig.contract A pre post wa (stack + 16) leak).pre s) (h64 : stack + 24 ≤ 2 ^ 64 := by decide) :
    VerifiedScrubbed target (goFramed c) (sig.contract A pre post wa (stack + 16) leak) rb :=
  goFramed_scrubbedS hA h (fun _ _ _ n hn => by rw [hi] at hn; cases hn) hk hc hd hpost hsat h64

theorem goFramed_spSafe {c : Prog isa} (h : c.all (fun i => !isa.writesSp i) = true) :
    (goFramed c).all (fun i => !isa.writesSp i) = true := by
  simp only [goFramed, Code.all, h, List.all_cons, List.all_nil]
  decide

/-- `goFramed_scrubbedS` of code with a cleanup `scrubKs` (`scrubAll`,
`scrubSel`), from its proof: the depth, the indirect calls and `SpSafe` of the
code without its cleanup. -/
theorem goFramed_scrubKsS {A : Abi isa} {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {K K' : Contract isa}
    {lm : Nat} {v : VecLevel} {rb n : Nat} {ks : List Nat} {c C : Prog isa}
    (h : VerifiedScrubbed target C K rb)
    (hpost : PostOut K rb)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ n) (hn : n ≤ stack)
    (hcs : ∀ s₁ s₂, A.pub s₁ s₂ → ∀ f ∈ UpperLock.inames c, s₁.syms f = s₂.syms f)
    (hC : C = scrubKs v rb n ks c (lm := lm) := by rfl)
    (hK : K = sig.contract A pre post wa stack leak := by sig_rfl)
    (hK' : K' = sig.contract A pre post wa (stack + 16) leak := by sig_rfl)
    (hF : GoAbi A := by
      first | exact GoAbi.plain | exact GoAbi.consts _ | exact GoAbi.of _ _ (by decide) _)
    (hsat : ∃ s, (sig.contract A pre post wa (stack + 16) leak).pre s)
    (hk : (sig.words A.ptrBits).length ≤ 6 := by decide) (h64 : stack + 24 ≤ 2 ^ 64 := by decide) :
    VerifiedScrubbed target (goFramed C) K' rb := by
  subst hC hK hK'
  obtain ⟨hdep, hin⟩ := scrubKs_depth (v := v) (rb := rb) (ks := ks) (lm := lm) hd
  exact goFramed_scrubbedS hF h (by rw [hin]; exact hcs) hk (SpSafe.of_all (scrubKs_spSafe hsp))
    (Nat.le_trans hdep hn) hpost hsat h64

/-- `goFramed_scrubKsS` of code that calls nothing indirectly. -/
theorem goFramed_scrubKs {A : Abi isa} {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {K K' : Contract isa}
    {lm : Nat} {v : VecLevel} {rb n : Nat} {ks : List Nat} {c C : Prog isa}
    (h : VerifiedScrubbed target C K rb)
    (hpost : PostOut K rb)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ n) (hn : n ≤ stack)
    (hi : (UpperLock.inames c).isEmpty = true)
    (hC : C = scrubKs v rb n ks c (lm := lm) := by rfl)
    (hK : K = sig.contract A pre post wa stack leak := by sig_rfl)
    (hK' : K' = sig.contract A pre post wa (stack + 16) leak := by sig_rfl)
    (hF : GoAbi A := by
      first | exact GoAbi.plain | exact GoAbi.consts _ | exact GoAbi.of _ _ (by decide) _)
    (hsat : ∃ s, (sig.contract A pre post wa (stack + 16) leak).pre s)
    (hk : (sig.words A.ptrBits).length ≤ 6 := by decide) (h64 : stack + 24 ≤ 2 ^ 64 := by decide) :
    VerifiedScrubbed target (goFramed C) K' rb :=
  goFramed_scrubKsS h hpost hsp hd hn
    (fun _ _ _ _ hf => absurd (List.isEmpty_iff.mp hi ▸ hf) List.not_mem_nil) hC hK hK' hF hsat hk h64

/-- `Abi.withFns`, whose functions' addresses are public, changes nothing
`goFramed` needs. -/
theorem goAbi_fns (x : String) (xs : List String) : GoAbi (abi.withFns (x :: xs)) :=
  { scrubAbi_fns x xs with
    wfIn := GoAbi.plain.wfIn
    pubIn := fun s₁ s₂ h => ⟨GoAbi.plain.pubIn _ _ h.1, fun f hf => by
      show (GoFramed.goInner s₁).syms f = (GoFramed.goInner s₂).syms f
      rw [goInner_syms, goInner_syms]; exact h.2 f hf⟩
    rdIn := GoAbi.plain.rdIn
    mono := GoAbi.plain.mono }

/-- A function that stores the addresses of the functions it calls in its
frame and calls its body (`verifiedScrubbedSlottedR`), in Go's frame. -/
theorem goFramedSlottedR {lm : Nat} {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
    {c c' : Prog isa} {name x : String} {xs : List String} {v : VecLevel} {rb k stack bytes j : Nat}
    (hb : VerifiedScrubbed target
      (scrubAll v rb (stack + bytes + 8) (Impl.ForwardCall.X86_64.forwardAt bytes j (x :: xs) name c') (lm := lm))
      (sig.contract (abi.withFns (x :: xs)) pre post wa (stack + bytes + 8) leak) rb)
    (hc : Slotted (slotOffs j (x :: xs)) 0 c c') (hsp : c'.all (fun i => !isa.writesSp i) = true)
    (hside : calleeSide c k stack = true)
    (hpost : PostOut (sig.contract (abi.withFns (x :: xs)) pre post wa (stack + bytes + 8) leak) rb)
    (hsat : ∃ s, (sig.contract abi pre post wa (stack + bytes + 8 + 16) leak).pre s)
    (hk : (sig.words abi.ptrBits).length ≤ 6) (h64 : stack + bytes + 8 + 24 ≤ 2 ^ 64) :
    VerifiedScrubbed target
      (goFramed (scrubAll v rb (stack + bytes + 8)
        (Impl.ForwardCall.X86_64.forwardAt bytes j (x :: xs) name c') (lm := lm)))
      (sig.contract (abi.withFns (x :: xs)) pre post wa (stack + bytes + 8 + 16) leak) rb := by
  simp only [calleeSide_eq, lvAll_eq, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hside
  obtain ⟨⟨hd, -⟩, hn⟩ := hside
  refine goFramed_scrubKsS (A := abi.withFns (x :: xs)) hb hpost (forwardAt_spSafe hsp) ?_ (Nat.le_refl _) ?_
    rfl rfl rfl (goAbi_fns x xs) hsat hk h64
  · simp only [Impl.ForwardCall.X86_64.forwardAt, Code.x86_64Depth, hc.depth, Instr.frameBytes]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.max_le.mpr ⟨Nat.zero_le _, Nat.add_le_add_right hd 8⟩) bytes)
      (Nat.le_of_eq (Nat.add_right_comm stack 8 bytes))
  · intro _ _ hp f hf
    have := hc.inames hn f (by simpa [Impl.ForwardCall.X86_64.forwardAt, UpperLock.inames] using hf)
    exact (show _ ∧ ∀ g ∈ x :: xs, _ from hp).2 f (by simpa [slotOffs, List.mem_map, Function.comp_def] using this)

/-- `verifiedScrubbedAllFns` in Go's frame: the same conditions, with a state
that meets the contract with the frame's 16 more bytes. -/
theorem goVerifiedScrubbedAllFns {lm : Nat} {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
    {stack : Nat} {x : String} {xs : List String} {c : Prog isa} (v : VecLevel) {rb : Nat}
    (h : Verified target c (sig.contract (abi.withFns (x :: xs)) pre post wa stack leak))
    (hpost : PostOut (sig.contract (abi.withFns (x :: xs)) pre post wa stack leak) rb)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ stack)
    (hlv : c.allInstrs (fun i => decide (i.vecLevelR ≤ v.level)) = true) (hmx : MxSame c)
    (hin : ∀ n ∈ UpperLock.inames c, n ∈ x :: xs) (hfp : noFp c = true)
    (hsat : ∃ s, (sig.contract abi pre post wa (stack + 16) leak).pre s)
    (hk : (sig.words abi.ptrBits).length ≤ 6) (h64 : stack + 24 ≤ 2 ^ 64)
    (hb : sig.retBits 64 = rb := by rfl) (hl : litSide stack rb = true := by decide) :
    VerifiedScrubbed target (goFramed (scrubAll v rb stack c (lm := lm)))
      (sig.contract (abi.withFns (x :: xs)) pre post wa (stack + 16) leak) rb :=
  goFramed_scrubKsS (A := abi.withFns (x :: xs))
    (verifiedScrubbedAllFns (lm := lm) v h hpost hsp hd hlv hmx hin hfp hb hl) hpost hsp hd (Nat.le_refl _)
    (fun _ _ hp f hf => (show _ ∧ ∀ g ∈ x :: xs, _ from hp).2 f (hin f hf))
    rfl rfl rfl (goAbi_fns x xs) hsat hk h64

/-- `verifiedScrubbedSlottedR` in Go's frame: the same conditions, with a
state that meets the contract with the frame's 16 more bytes. -/
theorem goVerifiedScrubbedSlottedR {lm : Nat} {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
    {stack bytes j : Nat} {name x : String} {xs : List String} {c c' : Prog isa} (v : VecLevel) {rb : Nat}
    (h : Verified target c (sig.contract abi pre post wa stack leak))
    (hc : Slotted (slotOffs j (x :: xs)) 0 c c')
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hside : calleeSide c v.level stack = true)
    (hk : (sig.words abi.ptrBits).length ≤ 6) (hln : Sig.noLists sig.params = true)
    (hb : 8 * (j + (x :: xs).length) ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0)
    (hst : stack + bytes + 8 + 24 ≤ 2 ^ 64)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs m₂ →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' r →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' r)
    (hpostOut : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs m →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r)
    (hsat : ∃ s, (sig.contract abi pre post wa (stack + bytes + 8 + 16) leak).pre s)
    (hleak : LeakLocalP pre leak)
    (hrb : sig.retBits 64 = rb := by rfl) (hl : litSide (stack + bytes + 8) rb = true := by decide) :
    VerifiedScrubbed target
      (goFramed (scrubAll v rb (stack + bytes + 8)
        (Impl.ForwardCall.X86_64.forwardAt bytes j (x :: xs) name c') (lm := lm)))
      (sig.contract (abi.withFns (x :: xs)) pre post wa (stack + bytes + 8 + 16) leak) rb := by
  have hsat' : ∃ s, (sig.contract abi pre post wa (stack + bytes + 8) leak).pre s :=
    hsat.elim fun s hs => ⟨s, FrameAbi.plain.preMono hk (Nat.le_add_right _ 16) hs⟩
  have hv := verifiedScrubbedSlottedR (lm := lm) (name := name) v h hc hsp hside hk hln hb (by omega) hpre hpost
    hpostOut hsat' hleak hrb hl
  subst hrb
  exact goFramedSlottedR hv hc (hc.all (fun _ => rfl) hsp) hside
    (PostOut.withFns (postOut_of_local_pre ScrubAbi.plain hpostOut)) hsat hk hst

end

end VG.X86_64
