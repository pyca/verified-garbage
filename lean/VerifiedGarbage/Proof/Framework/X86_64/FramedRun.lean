module

public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Proof.Framework.X86_64.CallInline
public import VerifiedGarbage.Proof.Framework.X86_64.Depth
import VerifiedGarbage.Proof.Framework.X86_64.Syms
public import VerifiedGarbage.Proof.Framework.X86_64.Frame
public import VerifiedGarbage.TCB.X86_64.Residue
import VerifiedGarbage.Proof.Framework.X86_64.Inline
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Framework.Offset

/-!
# The run of code with a frame record above it (x86-64)

Code reads and writes memory only within the regions its state permits and,
for its frames and calls, within the stack it uses below `rsp`
(`Code.x86_64Depth`). So the bytes of a region `H` outside both cannot
change what it does: run from the same state with other bytes in `H`, it
leaves the same trace and the same state, with those bytes in `H`
(`Exec.over`). `framed`'s record is such a region for the code it wraps.
-/

@[expose] public section

namespace VG.X86_64

/-- `s`, but the bytes of `H` from `hv`. -/
def State.over (H : Region) (hv : Mem) (s : State) : State := s.patch H hv s.unknowns

section
variable {H : Region} {hv : Mem}

@[simp] theorem State.over_gpr (s : State) : (s.over H hv).gpr = s.gpr := rfl
@[simp] theorem State.over_rd (s : State) : (s.over H hv).rd = s.rd := rfl
@[simp] theorem State.over_wr (s : State) : (s.over H hv).wr = s.wr := rfl
@[simp] theorem State.over_mem (s : State) : (s.over H hv).mem = overlay H hv s.mem := rfl
@[simp] theorem State.over_unknowns (s : State) : (s.over H hv).unknowns = s.unknowns := rfl
@[simp] theorem State.over_mxcsr (s : State) : (s.over H hv).mxcsr = s.mxcsr := rfl
@[simp] theorem State.over_syms (s : State) : (s.over H hv).syms = s.syms := rfl

theorem exec_over {s : State} (hc : Clear H s) (i : Instr) :
    exec i (s.over H hv) = (exec i s).map (State.over H hv) := by
  rw [State.over, exec_patch hc]
  cases h : exec i s with
  | none => rfl
  | some s₁ => simp only [Option.map_some, State.over, exec_unknowns h]

theorem execBlock_over {l : List Instr} {s : State} (hc : Clear H s) :
    execBlock isa l (s.over H hv) = (execBlock isa l s).map fun p => (p.1.over H hv, p.2) :=
  execBlock_F (fun i _ _ hs => ⟨exec_over hs i, fun _ => addrs_patch hs⟩) hc

/-- Memory with `H` overlaid reads as without it outside `H`. -/
theorem overlay_readW_out {m : Mem} {a : Addr} {w : Nat} (hw : w / 8 < 2 ^ 64)
    (h : (Region.mk a (w / 8)).Disjoint H) : (overlay H hv m).readW a w = m.readW a w :=
  overlay_readW hw fun x hx => h x (by simp only [Region.Contains]; omega)

theorem overlay_writeW_out {m : Mem} {a : Addr} {w : Nat} {v : BitVec w}
    (h : (Region.mk a (w / 8)).Disjoint H) : (overlay H hv m).writeW a v = overlay H hv (m.writeW a v) :=
  overlay_writeW fun x hx => h x (by simp only [Region.Contains]; omega)

/-- A release outside `H` leaves `H` overlaid. -/
theorem overlay_lose {m : Mem} {a : Addr} {n : Nat} {u : Nat → BitVec 64} (h : (Region.mk a n).Disjoint H) :
    lose (overlay H hv m) a n u = overlay H hv (lose m a n u) := by
  funext x
  simp only [lose, overlay]
  by_cases hx : (x - a).toNat < n
  · have hH := h x (by simp only [Region.Contains]; omega)
    simp only [hx, ite_true, hH, ite_false]
  · simp only [hx, ite_false]

theorem Region.Disjoint.sub_left' {A B : Region} (h : B.Disjoint H) (hs : Region.Sub A B) : A.Disjoint H :=
  fun x hx => h x (hs x hx)

/-- `push r` for each of `rs`, from `s` with `H` overlaid, if `H` is apart from the
bytes they take. -/
theorem pushRegs_over : ∀ (rs : List Reg) (s : State), .rsp ∉ rs → 8 * rs.length ≤ (s.gpr .rsp).toNat →
    (below (s.gpr .rsp) (8 * rs.length)).Disjoint H →
    pushRegs (s.over H hv) rs = (pushRegs s rs).over H hv
  | [], _, _, _, _ => rfl
  | r :: rs, s, hrs, hn, hd => by
    simp only [List.mem_cons, not_or] at hrs
    rw [List.length_cons] at hn hd
    have hw : (Region.mk (s.gpr .rsp - 8) (64 / 8)).Disjoint H :=
      Region.Disjoint.sub_left' hd fun x hx => (below_call (s.gpr .rsp) (by omega_using [])
        (by omega_using [hn, (s.gpr .rsp).isLt])).byte (by simp only [Region.Contains] at hx; omega)
    let s₁ : State := { s.setReg .rsp (s.gpr .rsp - 8) with mem := s.mem.writeW (s.gpr .rsp - 8) (s.gpr r) }
    have e : ({ (s.over H hv).setReg .rsp ((s.over H hv).gpr .rsp - 8) with
        mem := (s.over H hv).mem.writeW ((s.over H hv).gpr .rsp - 8) ((s.over H hv).gpr r) } : State) =
        s₁.over H hv := by
      simp only [State.over_gpr, State.over_mem, overlay_writeW_out hw]; rfl
    have hsp : s₁.gpr .rsp = s.gpr .rsp - 8 := by simp [s₁, State.setReg]
    have hn' : (s₁.gpr .rsp).toNat = (s.gpr .rsp).toNat - 8 := by
      rw [hsp]; have := (s.gpr .rsp).isLt; bv_omega_arith
    show pushRegs _ rs = (pushRegs s₁ rs).over H hv
    rw [e]
    refine pushRegs_over rs s₁ hrs.2 (by omega_using [hn, hn']) (Region.Disjoint.sub_left' hd ?_)
    rw [hsp]
    exact fun x hx => by rw [Nat.mul_succ]; exact below_below (s.gpr .rsp) 8 _ x hx

/-- A byte `d + w` bytes or less above `b` is less than `n ≥ d + w` above it. -/
theorem toNat_sub_off {b x : Addr} {d w n : Nat} (hx : (x - (b + BitVec.ofNat 64 d)).toNat < w)
    (h : d + w ≤ n) : (x - b).toNat < n := by
  have e : x - b = (x - (b + BitVec.ofNat 64 d)) + BitVec.ofNat 64 d := by
    bv_omega
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := Nat.mod_le ((x - (b + BitVec.ofNat 64 d)).toNat + d % 2 ^ 64) (2 ^ 64)
  have := Nat.mod_le d (2 ^ 64)
  omega

theorem push_over {i : Instr} {s s₁ : State} (h : isa.push i s = some s₁) (hn : i.frameBytes < 2 ^ 64)
    (hd : (below (s.gpr .rsp) i.frameBytes).Disjoint H) : isa.push i (s.over H hv) = some (s₁.over H hv) := by
  cases i <;> simp only [isa, push, reduceCtorEq] at h ⊢
  case push rs =>
    split at h <;> [rename_i hc; cases h]
    cases h
    refine (ite_eq_left hc).trans ?_
    rw [pushRegs_over rs s hc.2.1 hc.2.2 hd]
    rfl
  case subRsp bytes =>
    split at h <;> [rename_i hc; cases h]
    cases h
    refine (ite_eq_left hc).trans ?_
    rfl
  case allocDyn r tmp max =>
    split at h <;> [rename_i hc; cases h]
    cases h
    refine (ite_eq_left hc).trans ?_
    have hw : (Region.mk ((s.gpr .rsp) - BitVec.ofNat 64 ((s.gpr r).toNat + 8)) (64 / 8)).Disjoint H :=
      Region.Disjoint.sub_left' hd fun x hx =>
        below_sub (a := (s.gpr r).toNat + 8) (by simp only [Instr.frameBytes]; omega_using [hc.2.1]) hn x
          ((Offset.contains_below (s.gpr .rsp) (a := (s.gpr r).toNat + 8) (b := (s.gpr r).toNat + 8) (n := 8)
            (m := (s.gpr r).toNat + 8) (Nat.le_refl _) (by omega)
            (by omega_using [hc.2.2.2.1, (s.gpr Reg.rsp).isLt])).byte (by simp only [Region.Contains] at hx; omega))
    simp only [State.over_gpr, State.over_mem, overlay_writeW_out hw]
    rfl

theorem pop_over {j : Instr} {s₁ s₂ s' : State} (h : isa.pop j s₁ s₂ = some s')
    (hd : ∀ f, s₁.wr.head? = some f → (Region.mk (s₁.gpr .rsp) ((f.base - s₁.gpr .rsp).toNat + f.len)).Disjoint H) :
    isa.pop j (s₁.over H hv) (s₂.over H hv) = some (s'.over H hv) := by
  cases j <;> simp only [isa, pop, reduceCtorEq] at h ⊢
  case pop r k =>
    split at h <;> [rename_i hc; cases h]
    cases h
    refine (ite_eq_left hc).trans ?_
    have hf := hd _ hc.2.2.2.2
    simp only [BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add, ← hc.2.2.1] at hf
    have e := popReg_withMem r k s₂ (overlay H hv s₂.mem) s₂.unknowns fun i hi =>
      overlay_readW_out (by decide) (Region.Disjoint.sub_left' hf fun x hx => by
        simp only [Region.Contains] at hx ⊢
        have := toNat_sub_off (n := 8 * k) (by omega : (x - (s₂.gpr .rsp + BitVec.ofNat 64 (8 * i))).toNat < 8)
          (by omega)
        omega)
    simp only [State.over, State.patch] at e ⊢
    rw [e, overlay_lose hf]
  case addRsp bytes =>
    split at h <;> [rename_i hc; cases h]
    cases h
    refine (ite_eq_left hc).trans ?_
    have hf := hd _ hc.2.2.2.2.2
    simp only [BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add, ← hc.2.2.2.1] at hf
    simp only [State.over_gpr, State.over_mem, overlay_lose hf]
    rfl
  case freeDyn =>
    cases hh : s₁.wr.head? with
    | none => simp only [hh, reduceCtorEq] at h
    | some f =>
      obtain ⟨b, v⟩ := f
      simp only [hh] at h
      simp only [State.over_wr, hh]
      split at h <;> [rename_i hc; cases h]
      cases h
      have hf := hd _ hh
      dsimp only at hf
      rw [hc.1, BitVec.add_comm _ (8 : Addr), BitVec.add_sub_cancel, show ((8 : Addr)).toNat = 8 from rfl,
        Nat.add_comm, ← hc.2.1] at hf
      have hr : (overlay H hv s₂.mem).readW (s₂.gpr .rsp) 64 = s₂.mem.readW (s₂.gpr .rsp) 64 :=
        overlay_readW_out (by decide) (Region.Disjoint.sub_left' hf fun x hx => by
          simp only [Region.Contains] at hx ⊢; omega)
      refine (ite_eq_left (show _ ∧ _ ∧ _ ∧ (overlay H hv s₂.mem).readW (s₂.gpr .rsp) 64 = _ from
        ⟨hc.1, hc.2.1, hc.2.2.1, hr.trans hc.2.2.2⟩)).trans ?_
      simp only [State.over_mem, State.over_gpr, State.over_unknowns, overlay_lose hf]
      rfl

theorem call_over {s : State} (hd : (Region.mk (s.gpr .rsp - 8) 8).Disjoint H) :
    isa.call (s.over H hv) = some (s.callEntry.over H hv) := by
  simp only [isa, call, State.over_gpr, State.over_mem, State.over_unknowns]
  rw [overlay_writeW_out hd]
  rfl

theorem ret_over {s₁ s₂ s' : State} (h : isa.ret s₁ s₂ = some s')
    (hd : (Region.mk (s₂.gpr .rsp) 8).Disjoint H) :
    isa.ret (s₁.over H hv) (s₂.over H hv) = some (s'.over H hv) := by
  simp only [isa, ret] at h ⊢
  split at h <;> [rename_i hc; cases h]
  cases h
  have h₂ : (overlay H hv s₂.mem).readW (s₂.gpr .rsp) 64 = s₂.mem.readW (s₂.gpr .rsp) 64 :=
    overlay_readW_out (by decide) hd
  have h₁ : (overlay H hv s₁.mem).readW (s₁.gpr .rsp) 64 = s₁.mem.readW (s₁.gpr .rsp) 64 :=
    overlay_readW_out (by decide) (by rw [← hc.1]; exact hd)
  simp only [State.over_gpr, State.over_mem, h₁, h₂]
  refine (ite_eq_left hc).trans ?_
  rfl

theorem icall_over {s : State} (hc : Clear H s) (i : Instr) : isa.icall i (s.over H hv) = isa.icall i s := by
  cases i with
  | callm m => exact load64_patch hc _
  | _ => rfl

theorem addrs_over {i : Instr} (hi : i.leaksLoad = false) (s : State) : isa.addrs i (s.over H hv) = isa.addrs i s :=
  addrs_patch_of hi

theorem callAddrs_over (s : State) : isa.callAddrs (s.over H hv) = isa.callAddrs s := rfl
theorem retAddrs_over (s : State) : isa.retAddrs (s.over H hv) = isa.retAddrs s := rfl
theorem fnAddr_over (s : State) (n : String) : isa.fnAddr (s.over H hv) n = isa.fnAddr s n := rfl

theorem eval_over (k : Cond) (s : State) : eval k (s.over H hv) = eval k s := eval_patch k

/-- The return address of a call from `sp` is in the `n ≥ 8` bytes below it. -/
theorem below_call_sub {sp : Addr} {n : Nat} (h₁ : 8 ≤ n) (h₂ : n < 2 ^ 64) :
    Region.Sub ⟨sp - 8, 8⟩ (below sp n) := fun x hx =>
  (below_call sp h₁ h₂).byte (by simp only [Region.Contains] at hx; omega)

/-- Code runs from `s` with other bytes in a region `H` apart from the regions
it may access and from the stack it uses below `rsp` as from `s`, and leaves
those bytes in `H`. -/
theorem Exec.over {c : Prog isa} {s s' : State} {t : List Leak} (h : Exec isa c s t s') (hc : SpSafe c)
    (hd : c.x86_64Depth < 2 ^ 64) (hC : Clear H s) (hB : (below (s.gpr .rsp) c.x86_64Depth).Disjoint H) :
    Exec isa c (s.over H hv) t (s'.over H hv) := by
  induction h with
  | block h => exact .block (by rw [execBlock_over hC, h]; rfl)
  | @seq c₁ c₂ _ s₂ _ _ _ h₁ _ ih₁ ih₂ =>
    have hc₁ : SpSafe c₁ := fun i hi => hc i (List.mem_append_left _ hi)
    have hc₂ : SpSafe c₂ := fun i hi => hc i (List.mem_append_right _ hi)
    simp only [Code.x86_64Depth] at hd hB
    refine .seq (ih₁ hc₁ (by omega_using [hd]) hC (Region.Disjoint.sub_left' hB (below_sub (by omega_using []) hd)))
      (ih₂ hc₂ (by omega_using [hd]) (hC.of_exec h₁) ?_)
    rw [Exec.rsp hc₁ h₁]
    exact Region.Disjoint.sub_left' hB (below_sub (by omega_using []) hd)
  | iteT hk _ ih =>
    simp only [Code.x86_64Depth] at hd hB
    exact .iteT ((eval_over _ _).trans hk) (ih (fun i hi => hc i (List.mem_append_left _ hi)) (by omega_using [hd]) hC
      (Region.Disjoint.sub_left' hB (below_sub (by omega_using []) hd)))
  | iteF hk _ ih =>
    simp only [Code.x86_64Depth] at hd hB
    exact .iteF ((eval_over _ _).trans hk) (ih (fun i hi => hc i (List.mem_append_right _ hi)) (by omega_using [hd]) hC
      (Region.Disjoint.sub_left' hB (below_sub (by omega_using []) hd)))
  | loopExit _ hk ih => exact .loopExit (ih hc hd hC hB) ((eval_over _ _).trans hk)
  | @loopNext body _ _ _ _ _ _ h₁ hk _ ih₁ ih₂ =>
    refine .loopNext (ih₁ hc hd hC hB) ((eval_over _ _).trans hk) (ih₂ hc hd (hC.of_exec h₁) ?_)
    rw [Exec.rsp (c := body) hc h₁]; exact hB
  | @frame i j b s₀ s₁ s₂ s₃ _ hp _ hq ih =>
    simp only [Code.x86_64Depth] at hd hB
    have hb : SpSafe b := fun x hx => hc x (by simp [instrs, hx])
    obtain ⟨n, k, hn, hk, hns, e₁, w₁, -⟩ := push_frameD hp
    have hF : (below (s₀.gpr .rsp) n).Disjoint H :=
      Region.Disjoint.sub_left' hB (below_sub (by omega_using [hn]) hd)
    have hp' := push_over (hv := hv) hp (by omega_using [hd])
      (Region.Disjoint.sub_left' hB (below_sub (by omega_using []) hd))
    have hk' : (BitVec.ofNat 64 k).toNat = k := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hk, hns, (s₀.gpr Reg.rsp).isLt])]
    have hC₁ : Clear H s₁ := by
      intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · rw [(push_eq hp).choose_spec.1] at hr; exact hC r (List.mem_append_left _ hr)
      rw [w₁, List.mem_cons] at hr
      rcases hr with rfl | hr
      · rw [e₁]
        exact Region.Disjoint.sub_left' hF (Offset.sub_base _ (by omega_using [hk]))
      · exact hC r (List.mem_append_right _ hr)
    have hB₁ : (below (s₁.gpr .rsp) b.x86_64Depth).Disjoint H := by
      rw [e₁]
      exact Region.Disjoint.sub_left' hB fun x hx =>
        below_sub (by omega_using [hn]) hd x (below_below _ _ _ x hx)
    have hq' := pop_over (hv := hv) hq fun f hf => by
      rw [w₁, List.head?_cons, Option.some.injEq] at hf
      subst hf
      dsimp only
      rw [BitVec.add_comm (s₁.gpr Reg.rsp), BitVec.add_sub_cancel, hk', Nat.add_sub_cancel' hk, e₁]
      exact hF
    have e := Exec.frame hp' (ih hb (by omega_using [hd]) hC₁ hB₁) hq'
    rwa [addrs_over (leaksLoad_push hp), addrs_over (leaksLoad_pop hq)] at e
  | @call nm b s₀ s₁ s₂ s₃ _ hc₁ hb hr ih =>
    simp only [Code.x86_64Depth] at hd hB
    have e₁ : s₁ = s₀.callEntry := (Option.some.inj ((call_callEntry s₀).symm.trans hc₁)).symm
    subst e₁
    have hR : (Region.mk (s₀.gpr .rsp - 8) 8).Disjoint H :=
      Region.Disjoint.sub_left' hB (below_call_sub (by omega_using []) hd)
    have hsp := (ret_gpr hr .rax).1
    simp only [State.callEntry_rsp] at hsp
    have h1 := call_over (hv := hv) hR
    have h2 : Exec isa b ((State.callEntry s₀).over H hv) _ (s₂.over H hv) :=
      ih hc (by omega_using [hd]) hC (by rw [State.callEntry_rsp]; exact Region.Disjoint.sub_left' hB (below_callee _ _))
    have h3 := ret_over (hv := hv) hr (by rw [hsp]; exact hR)
    have e := Exec.call (name := nm) h1 h2 h3
    rw [callAddrs_over, retAddrs_over] at e
    exact e
  | @icall i _ b nx s₀ s₁ s₂ s₃ _ hi hc₁ hb hr ih =>
    have hcb : SpSafe b := fun i hi => hc i (List.mem_cons_of_mem _ (List.mem_append_left _ hi))
    have hd' : b.x86_64Depth + 8 < 2 ^ 64 := by simp only [Code.x86_64Depth] at hd; omega_using [hd]
    have hB' : (below (s₀.gpr .rsp) (b.x86_64Depth + 8)).Disjoint H :=
      Region.Disjoint.sub_left' hB (below_sub (by simp only [Code.x86_64Depth]; omega_using []) hd)
    have e₁ : s₁ = s₀.callEntry := (Option.some.inj ((call_callEntry s₀).symm.trans hc₁)).symm
    subst e₁
    have hR : (Region.mk (s₀.gpr .rsp - 8) 8).Disjoint H :=
      Region.Disjoint.sub_left' hB' (below_call_sub (by omega_using []) hd')
    have hsp := (ret_gpr hr .rax).1
    simp only [State.callEntry_rsp] at hsp
    have e := Exec.icall (i := i) (name := _) (next := nx) ((icall_over hC i).trans hi) (call_over (hv := hv) hR)
      (ih hcb (by omega_using [hd']) hC
        (by rw [State.callEntry_rsp]; exact Region.Disjoint.sub_left' hB' (below_callee _ _)))
      (ret_over hr (by rw [hsp]; exact hR))
    rwa [addrs_over (leaksLoad_icall hi), fnAddr_over, callAddrs_over, retAddrs_over] at e
  | @icallNext i nm bd n' b' nn _ _ _ _ hi hne _ ih =>
    have hcn : SpSafe (.icall i n' b' nn) :=
      fun i hi => hc i (List.mem_cons_of_mem _ (List.mem_append_right _ hi))
    have hle : (Code.icall i n' b' nn).x86_64Depth ≤ (Code.icall i nm bd (.icall i n' b' nn)).x86_64Depth :=
      Nat.le_max_right _ _
    exact .icallNext ((icall_over hC i).trans hi) hne
      (ih hcn (by omega_using [hd, hle]) hC (Region.Disjoint.sub_left' hB (below_sub hle hd)))

theorem State.over_over (s : State) (a b : Mem) : (s.over H a).over H b = s.over H b := by
  simp only [State.over, State.patch]
  congr 1
  funext x
  simp only [overlay]
  split <;> rfl

theorem State.over_self (s : State) : s.over H s.mem = s := State.patch_self H s

end

/-! ## The run of `framed c` -/

namespace Framed
open VG.Impl.Frame.X86_64

/-- The pop of a frame of one word into `r`, from the state `s₂` its body ends in. -/
def popOne (r : Reg) (s₂ : State) : State :=
  { popReg s₂ r 1 with
    wr := s₂.wr.tail
    mem := lose s₂.mem (s₂.gpr .rsp) (8 * 1) s₂.unknowns
    unknowns := fun n => s₂.unknowns (n + 2 * 1) }

theorem pop_popOne {r : Reg} {s₁ s₂ : State} (hr : r ≠ .rsp) (hsp : s₂.gpr .rsp = s₁.gpr .rsp)
    (hw : s₂.wr = s₁.wr) (hh : s₁.wr.head? = some ⟨s₁.gpr .rsp, 8 * 1⟩) :
    isa.pop (.pop r 1) s₁ s₂ = some (popOne r s₂) := by
  simp only [isa, pop]
  exact ite_eq_left ⟨Nat.one_ne_zero, hr, hsp, hw, hh⟩

theorem popOne_gpr (r : Reg) (s₂ : State) (q : Reg) :
    (popOne r s₂).gpr q = if q = .rsp then s₂.gpr .rsp + 8 else if q = r then s₂.mem.readW (s₂.gpr .rsp) 64
      else s₂.gpr q := by
  simp only [popOne, popReg, State.setReg]

@[simp] theorem popOne_rd (r : Reg) (s₂ : State) : (popOne r s₂).rd = s₂.rd := rfl
@[simp] theorem popOne_wr (r : Reg) (s₂ : State) : (popOne r s₂).wr = s₂.wr.tail := rfl
@[simp] theorem popOne_mem (r : Reg) (s₂ : State) :
    (popOne r s₂).mem = lose s₂.mem (s₂.gpr .rsp) (8 * 1) s₂.unknowns := rfl
@[simp] theorem popOne_mxcsr (r : Reg) (s₂ : State) : (popOne r s₂).mxcsr = s₂.mxcsr := rfl

/-- The state after `push rbp; mov rbp, rsp`. -/
def recTop (s : State) : State := (pushed [.rbp] s).setReg .rbp ((pushed [.rbp] s).gpr .rsp)

/-- The state after `push rbp; mov rbp, rsp; push rbx`, from which `framed c` runs `c`. -/
def recState (s : State) : State := pushed [.rbx] (recTop s)

/-- The frame record, and the return address above it. -/
def recRegion (s : State) : Region := ⟨s.gpr .rsp - 8 - 8, 24⟩

/-- The state `framed c` runs `c` from, but with the memory and the regions of `s`. -/
def inner (s : State) : State := ((recState s).withRegions s.rd s.wr).over (recRegion s) s.mem

theorem recTop_gpr (s : State) (q : Reg) :
    (recTop s).gpr q = if q = .rbp then s.gpr .rsp - 8 else if q = .rsp then s.gpr .rsp - 8 else s.gpr q := by
  have h₁ := pushed_rsp [.rbp] s
  simp only [recTop, State.setReg]
  by_cases hq : q = .rbp
  · subst hq; simp [h₁]
  · by_cases hs : q = .rsp
    · subst hs; simp [h₁]
    · simp only [hq, hs, ite_false, pushed_gpr _ _ hs]

theorem recState_gpr (s : State) (q : Reg) :
    (recState s).gpr q = if q = .rsp then s.gpr .rsp - 8 - 8 else if q = .rbp then s.gpr .rsp - 8 else s.gpr q := by
  by_cases hs : q = .rsp
  · subst hs
    rw [recState, pushed_rsp, recTop_gpr]; simp
  · rw [recState, pushed_gpr _ _ hs, recTop_gpr]
    by_cases hq : q = .rbp <;> simp [hq, hs]

@[simp] theorem recState_rd (s : State) : (recState s).rd = s.rd := by
  simp [recState, recTop, State.setReg]

theorem recState_wr (s : State) :
    (recState s).wr = ⟨s.gpr .rsp - 8 - 8, 8⟩ :: ⟨s.gpr .rsp - 8, 8⟩ :: s.wr := by
  simp only [recState, pushed_wr, recTop_gpr]
  simp [recTop, State.setReg]

theorem inner_gpr (s : State) (q : Reg) :
    (inner s).gpr q = if q = .rsp then s.gpr .rsp - 8 - 8 else if q = .rbp then s.gpr .rsp - 8 else s.gpr q :=
  recState_gpr s q

@[simp] theorem inner_rd (s : State) : (inner s).rd = s.rd := rfl
@[simp] theorem inner_wr (s : State) : (inner s).wr = s.wr := rfl

theorem recState_mem (s : State) :
    (recState s).mem = (s.mem.writeW (s.gpr .rsp - 8) (s.gpr .rbp)).writeW (s.gpr .rsp - 8 - 8) (s.gpr .rbx) := by
  have h := recTop_gpr s
  simp only [recState, pushed, pushRegs]
  rw [h .rsp, h .rbx]
  simp [recTop, pushed, pushRegs, State.setReg]

/-- Outside the record (and the return address), `framed`'s pushes leave memory as it was. -/
theorem recState_mem_out (s : State) {x : Addr} (hx : ¬ (recRegion s).Contains x 1) :
    (recState s).mem x = s.mem x := by
  simp only [recRegion, Region.Contains] at hx
  rw [recState_mem]
  simp only [Mem.writeW, Mem.write]
  split
  · rename_i h1; exfalso; exact hx (by bv_omega)
  · split
    · rename_i h2; exfalso; exact hx (by bv_omega)
    · rfl

theorem inner_mem (s : State) : (inner s).mem = s.mem := by
  funext x
  simp only [inner, State.over_mem, overlay]
  split
  · rfl
  · rename_i hx; exact recState_mem_out s hx

/-- `c`'s run from `inner s`, in `framed`'s frames. -/
def wide (s u : State) : State := (u.over (recRegion s) (recState s).mem).withRegions (recState s).rd (recState s).wr

/-- The state `framed c` ends in, from the state `u` its code `c` ends in when it runs from `inner s`. -/
def framedEnd (s u : State) : State := popOne .rbp (popOne .rbx (wide s u))

/-- The trace of `framed c` from a state whose `rsp` is `sp`, of a run of `c` whose trace is `t`. -/
def framedTrace (sp : Addr) (t : List Leak) : List Leak :=
  [.addr (sp - 8)] ++ ([.addr (sp - 8 - 8)] ++ t ++ [.addr (sp - 8 - 8)]) ++ [.addr (sp - 8)]

theorem inner_over (s : State) : (inner s).over (recRegion s) (recState s).mem = (recState s).withRegions s.rd s.wr := by
  rw [inner, State.over_over]
  exact State.over_self _

/-- A run of `c` from `inner s` is one of `framed c` from `s`. -/
theorem framed_run {c : Prog isa} {s : State} {t : List Leak} {u : State} (hn : 16 ≤ (s.gpr .rsp).toNat)
    (hc : SpSafe c) (hd : c.x86_64Depth < 2 ^ 64) (hC : Clear (recRegion s) s)
    (hB : (below (s.gpr .rsp - 8 - 8) c.x86_64Depth).Disjoint (recRegion s))
    (he : Exec isa c (inner s) t u) (hsp : u.gpr .rsp = s.gpr .rsp - 8 - 8) :
    Exec isa (framed c) s (framedTrace (s.gpr .rsp) t) (framedEnd s u) := by
  have hsp8 : 8 ≤ ((pushed [.rbp] s).gpr .rsp).toNat := by
    rw [pushed_rsp]; have := (s.gpr .rsp).isLt; simp only [List.length_singleton]; bv_omega
  have hp₁ : isa.push (.push [.rbp]) s = some (pushed [.rbp] s) :=
    push_pushed (by simp) (by simp) (by simp; omega)
  have hb : execBlock isa [.mov .rbp (.reg .rsp)] (pushed [.rbp] s) = some (recTop s, []) := rfl
  have hp₂ : isa.push (.push [.rbx]) (recTop s) = some (recState s) :=
    push_pushed (by simp) (by simp) (by
      simp only [List.length_singleton, recTop_gpr]; simp only [pushed_rsp, List.length_singleton] at hsp8
      simp; exact hsp8)
  have hbody : Exec isa c (recState s) t (wide s u) := by
    have e := Exec.over (hv := (recState s).mem) he hc hd hC (by rw [inner_gpr]; exact hB)
    rw [inner_over] at e
    have e2 := Exec.widen (rd := (recState s).rd) (wr := (recState s).wr) e
      (Covers.of_mem fun r hr => by
        simp only [State.withRegions_rd, State.withRegions_wr, List.mem_append] at hr
        simp only [recState_rd, recState_wr, List.mem_append, List.mem_cons]
        rcases hr with h | h <;> simp [h])
      (Covers.of_mem fun r hr => by
        simp only [State.withRegions_wr] at hr
        simp only [recState_wr, List.mem_cons]; simp [hr])
    rwa [State.withRegions_withRegions, State.withRegions_self] at e2
  have hrs : (recState s).gpr .rsp = s.gpr .rsp - 8 - 8 := by rw [recState_gpr]; simp
  have hq₂ : isa.pop (.pop .rbx 1) (recState s) (wide s u) = some (popOne .rbx (wide s u)) :=
    pop_popOne (by decide) (by simp only [wide, State.withRegions_gpr, State.over_gpr, hsp, hrs]) rfl
      (by rw [recState_wr, hrs]; rfl)
  have hq₁ : isa.pop (.pop .rbp 1) (pushed [.rbp] s) (popOne .rbx (wide s u)) =
      some (popOne .rbp (popOne .rbx (wide s u))) := by
    refine pop_popOne (by decide) ?_ ?_ ?_
    · rw [popOne_gpr, pushed_rsp]
      simp only [ite_true, wide, State.withRegions_gpr, State.over_gpr, hsp, List.length_singleton]
      bv_omega
    · rw [popOne_wr, pushed_wr]
      simp only [wide, State.withRegions_wr, recState_wr, List.tail_cons, List.length_singleton]
      rfl
    · rw [pushed_wr, pushed_rsp]; rfl
  have e := Exec.frame hp₁ (Exec.seq (Exec.block hb) (Exec.frame hp₂ hbody hq₂)) hq₁
  have ht : framedTrace (s.gpr .rsp) t = (isa.addrs (.push [.rbp]) s).map Leak.addr ++
      ([] ++ ((isa.addrs (.push [.rbx]) (recTop s)).map Leak.addr ++ t ++
        (isa.addrs (.pop .rbx 1) (wide s u)).map Leak.addr)) ++
      (isa.addrs (.pop .rbp 1) (popOne .rbx (wide s u))).map Leak.addr := by
    simp only [framedTrace, addrs, List.length_singleton, List.range_one, List.map_cons, List.map_nil,
      recTop_gpr, popOne_gpr, wide, State.withRegions_gpr, State.over_gpr, ite_true, List.nil_append]
    simp only [List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq, Leak.addr.injEq]
    refine ⟨by simp, by simp, ?_⟩
    simp only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero, List.cons.injEq, Leak.addr.injEq,
      and_true, List.append_cancel_left_eq]
    bv_omega
  rw [ht]; exact e

/-! ### What `framed c` returns -/

theorem overlay_readW_in {H : Region} {hv m : Mem} {a : Addr} {w : Nat}
    (h : ∀ i < w / 8, H.Contains (a + BitVec.ofNat 64 i) 1) : (overlay H hv m).readW a w = hv.readW a w :=
  Mem.readW_congr fun i hi => by simp only [overlay, h i hi, ite_true]

theorem lose_out {m : Mem} {a x : Addr} {n : Nat} {u : Nat → BitVec 64} (h : ¬ (x - a).toNat < n) :
    lose m a n u x = m x := by
  simp only [lose, h, ite_false]

theorem inner_mxcsr (s : State) : (inner s).mxcsr = s.mxcsr := by
  simp only [inner, State.over_mxcsr, State.withRegions_mxcsr, recState, pushed_mxcsr]
  exact pushed_mxcsr _ _

theorem inner_syms (s : State) : (inner s).syms = s.syms := by
  simp only [inner, State.over_syms, State.withRegions, recState, recTop, pushed, pushRegs_syms, State.setReg]

theorem framedEnd_mxcsr (s u : State) : (framedEnd s u).mxcsr = u.mxcsr := by
  simp [framedEnd, wide]

theorem framedEnd_rd (s u : State) : (framedEnd s u).rd = s.rd := by
  simp [framedEnd, wide]

theorem framedEnd_wr (s u : State) : (framedEnd s u).wr = s.wr := by
  simp [framedEnd, wide, recState_wr]

theorem framedEnd_unknowns (s u : State) : (framedEnd s u).unknowns = fun n => u.unknowns (n + 2 * 1 + 2 * 1) := by
  simp [framedEnd, wide, popOne, State.withRegions]

/-- Outside the record and the return address, `framed c` leaves memory as `c` does. -/
theorem framedEnd_mem_out (s u : State) (hsp : u.gpr .rsp = s.gpr .rsp - 8 - 8) {x : Addr}
    (hx : ¬ (recRegion s).Contains x 1) : (framedEnd s u).mem x = u.mem x := by
  have hx' := hx
  simp only [recRegion, Region.Contains] at hx
  simp only [framedEnd, popOne_mem, popOne_gpr, ite_true, wide, State.withRegions_mem, State.withRegions_gpr,
    State.over_mem, State.over_gpr, hsp]
  rw [lose_out (by bv_omega), lose_out (by bv_omega)]
  simp only [overlay, hx', ite_false]

theorem framedEnd_gpr (s u : State) (hsp : u.gpr .rsp = s.gpr .rsp - 8 - 8) (q : Reg) :
    (framedEnd s u).gpr q =
      if q = .rsp then s.gpr .rsp else if q = .rbp then s.gpr .rbp else if q = .rbx then s.gpr .rbx
      else u.gpr q := by
  simp only [framedEnd, popOne_gpr, popOne_mem, ite_true, wide, State.withRegions_mem, State.withRegions_gpr,
    State.over_mem, State.over_gpr, hsp]
  have hmem := recState_mem s
  have hbx : (recState s).mem.readW (s.gpr .rsp - 8 - 8) 64 = s.gpr .rbx := by
    rw [hmem, Mem.readW_writeW_self64]
  have hbp : (recState s).mem.readW (s.gpr .rsp - 8) 64 = s.gpr .rbp := by
    rw [hmem, Mem.readW_writeW_sep (fun x h₁ h₂ => by simp at h₁ h₂; bv_omega) (by decide),
      Mem.readW_writeW_self64]
  by_cases h₁ : q = .rsp
  · subst h₁; simp only [ite_true]; bv_omega
  · by_cases h₂ : q = .rbp
    · subst h₂
      simp only [h₁, ite_true, ite_false, reduceCtorEq]
      rw [Mem.readW_congr (m' := overlay (recRegion s) (recState s).mem u.mem) fun i hi => lose_out (by
        simp at hi; bv_omega)]
      rw [overlay_readW_in fun i hi => by simp at hi; simp only [recRegion, Region.Contains]; bv_omega]
      rw [show s.gpr .rsp - 8 - 8 + 8 = s.gpr .rsp - 8 by bv_omega, hbp]
    · by_cases h₃ : q = .rbx
      · subst h₃
        simp only [h₁, h₂, ite_true, ite_false]
        rw [overlay_readW_in fun i hi => by simp at hi; simp only [recRegion, Region.Contains]; bv_omega, hbx]
      · simp only [h₁, h₂, h₃, ite_false]

/-- `framed c` returns to the return address the caller pushed. -/
theorem framedEnd_ret (s u : State) (hsp : u.gpr .rsp = s.gpr .rsp - 8 - 8) :
    (framedEnd s u).mem.readW (s.gpr .rsp) 64 = s.mem.readW (s.gpr .rsp) 64 := by
  simp only [framedEnd, popOne_gpr, popOne_mem, ite_true, wide, State.withRegions_mem, State.withRegions_gpr,
    State.over_mem, State.over_gpr, hsp]
  rw [Mem.readW_congr (m' := overlay (recRegion s) (recState s).mem u.mem) fun i hi => by
    simp at hi
    rw [lose_out (by bv_omega), lose_out (by bv_omega)]]
  rw [overlay_readW_in fun i hi => by simp at hi; simp only [recRegion, Region.Contains]; bv_omega,
    recState_mem, Mem.readW_writeW_sep (fun x h₁ h₂ => by simp at h₁ h₂; bv_omega) (by decide),
    Mem.readW_writeW_sep (fun x h₁ h₂ => by simp at h₁ h₂; bv_omega) (by decide)]

/-! ### What `framed c` leaves behind -/

/-- Two states that agree outside their regions, and on `rsp`, give states
`framed c`'s code runs from that agree there too. -/
theorem Outside.inner {s₁ s₂ : State} (h : Outside 0 s₁ s₂) : Outside 0 (inner s₁) (inner s₂) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆⟩ := h
  have hsp := h₃ .rsp (by decide)
  refine ⟨h₁, h₂, fun r hr => ?_, ?_, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃,
    by rw [inner_mxcsr, inner_mxcsr]; exact h₁₄, h₁₅, fun x hx => ?_⟩
  · rw [inner_gpr, inner_gpr, hsp, h₃ r hr]
  · rw [inner_gpr, inner_gpr]; simpa using h₄
  · rw [inner_mem, inner_mem]; exact h₁₆ x hx

theorem inner_unknowns (s : State) : (inner s).unknowns = s.unknowns := rfl

/-- What `framed c` leaves in memory is a function of what its code leaves,
of what was in the record and the return address, and of the unknowns. -/
theorem framedEnd_mem_eq {s₁ s₂ u₁ u₂ : State} (hsp₁ : u₁.gpr .rsp = s₁.gpr .rsp - 8 - 8)
    (hsp₂ : u₂.gpr .rsp = s₂.gpr .rsp - 8 - 8) (hrsp : s₁.gpr .rsp = s₂.gpr .rsp)
    (hun : u₁.unknowns = u₂.unknowns) {x : Addr}
    (hW : overlay (recRegion s₁) (recState s₁).mem u₁.mem x = overlay (recRegion s₂) (recState s₂).mem u₂.mem x) :
    (framedEnd s₁ u₁).mem x = (framedEnd s₂ u₂).mem x := by
  have hw : ∀ (s : State) rd wr, (s.withRegions rd wr).unknowns = s.unknowns := fun _ _ _ => rfl
  simp only [framedEnd, popOne_mem, popOne_gpr, ite_true, wide, State.withRegions_mem, State.withRegions_gpr,
    State.over_mem, State.over_gpr, hsp₁, hsp₂, hrsp, lose]
  simp only [popOne, hw, State.over_unknowns, hun, hW]

end Framed

end VG.X86_64
