module

public import VerifiedGarbage.Proof.Framework.AArch64.TaintICall
public import VerifiedGarbage.Proof.Framework.AArch64.TaintSym
public import VerifiedGarbage.Proof.Framework.AArch64.VectorTaint
public import VerifiedGarbage.Proof.MlKem.AArch64.Optimized.KemMatrixCall
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.AArch64.VectorCaller
import VerifiedGarbage.Proof.MlKem.AArch64.Optimized.KemMatrixTiming
import VerifiedGarbage.Proof.MlKem.AArch64.Paired.BeginTiming
import VerifiedGarbage.Proof.MlKem.AArch64.Paired.PairTiming


/-! # Vector taint tracking with public addresses of read-only tables

This proof-only analysis extends the existing vector analysis exactly at
`adrSym`; the public contract must relate every named symbol address.
-/
@[expose] public section
namespace VG.Proof.MlKem.AArch64.Optimized.VectorSymbols
open VG VG.AArch64
open VG.AArch64.VectorTaint

def Agree (names : List String) (τ : T) (s u : State) : Prop :=
  VectorTaint.Agree τ s u ∧ ∀name∈names,s.syms name=u.syms name

def step (names : List String) (τ : T) (i : Instr) : Option T :=
  match i.sym with
  | some (d,name) => if name∈names then some (Taint.set τ.1 d true,τ.2) else VectorTaint.step τ i
  | none => VectorTaint.step τ i

theorem step_sound {names : List String} {τ τ' : T} {i : Instr} {s u s' u' : State}
    (h : Agree names τ s u) (hs : step names τ i=some τ')
    (es : exec i s=some s') (eu : exec i u=some u') :
    addrs i s=addrs i u ∧ Agree names τ' s' u' := by
  have hy : ∀name∈names,s'.syms name=u'.syms name := by
    intro name hn; rw [exec_syms es,exec_syms eu]; exact h.2 name hn
  unfold step at hs
  split at hs
  · rename_i d name hi
    obtain rfl := Instr.sym_eq hi
    split at hs
    · rename_i hn
      cases hs
      simp only [reduceExec,Option.some.injEq] at es eu
      subst es; subst eu
      exact ⟨rfl,⟨h.1.1.write .x d (p:=true) (fun _=>h.2 name hn),h.1.2⟩,hy⟩
    · have ht := VectorTaint.step_sound h.1 hs es eu
      exact ⟨ht.1,ht.2,hy⟩
  · have ht := VectorTaint.step_sound h.1 hs es eu
    exact ⟨ht.1,ht.2,hy⟩

/-! The step the kernel evaluates: `step` is built on `VectorTaint.step`, which
gives a taint whose sets are terms in the sets before, so no two taints of a
check are the same term, and the kernel analyses again code that repeats from
the same taint. `stepK` is `step` (`stepK_eq`), built on the vector analysis's
evaluated step (`VectorTaint.stepFn`): it matches on the instruction once with
its cases closed (`inline_match%`) and gives a taint whose set the instruction
writes is evaluated (`RegSet.force`). -/

/-- `step`, as a function of the instruction first. -/
def stepFn : Instr → List String → VectorTaint.Step
  | .adrSym d name => fun names => ⟨fun g v => (Taint.set g d (decide (name ∈ names))).force fun g' =>
      some (@Prod.mk (RegSet Reg) (RegSet VReg) g' v)⟩
  | i => fun _ => VectorTaint.stepFn i

/-- `stepFn`, with its cases closed (`inline_match%`). -/
def stepFnK : Instr → List String → VectorTaint.Step :=
  inline_match% stepFn VectorTaint.stepFn Taint.stepFn VectorTaint.scalar VectorTaint.ordinary

theorem stepFnK_eq (i : Instr) : stepFnK i = stepFn i := by cases i <;> rfl

/-- `step`, giving a taint that is evaluated. -/
def stepK (names : List String) (τ : T) (i : Instr) : Option T :=
  match τ with
  | (g, v) => (stepFnK i names).run g v

theorem vectorStepFn_run (g : RegSet Reg) (v : RegSet VReg) (i : Instr) :
    (VectorTaint.stepFn i).run g v = VectorTaint.step (g, v) i := by
  rw [← VectorTaint.stepFnK_eq]; exact congrFun (congrFun VectorTaint.stepK_eq (g, v)) i

theorem stepFn_of_sym_none {i : Instr} (h : i.sym = none) (names : List String) :
    stepFn i names = VectorTaint.stepFn i := by
  cases i <;> first | rfl | cases h

theorem stepK_eq (names : List String) : stepK names = step names := by
  funext ⟨g, v⟩ i
  show (stepFnK i names).run g v = step names (g, v) i
  rw [stepFnK_eq]
  cases hi : i.sym with
  | none =>
    rw [stepFn_of_sym_none hi, vectorStepFn_run]
    simp only [step, hi]
  | some p =>
    obtain ⟨d, name⟩ := p
    obtain rfl := Instr.sym_eq hi
    show some (Taint.set g d (decide (name ∈ names)), v) =
      if name ∈ names then some (Taint.set g d true, v) else VectorTaint.step (g, v) (.adrSym d name)
    by_cases hn : name ∈ names
    · rw [ite_eq_left hn, decide_eq_true hn]
    · rw [ite_eq_right hn, decide_eq_false hn]; rfl

def analysis (names : List String) : VG.Taint isa where
  T := T
  Agree := Agree names
  step := stepK names
  step_sound h hs := step_sound h ((congrFun (congrFun (stepK_eq names) _) _).symm.trans hs)
  condPub := VectorTaint.taint.condPub
  cond_sound h := VectorTaint.taint.cond_sound h.1
  meet := VectorTaint.taint.meet
  meet_left h := ⟨VectorTaint.taint.meet_left h.1,h.2⟩
  meet_right h := ⟨VectorTaint.taint.meet_right h.1,h.2⟩
  le := VectorTaint.taint.le
  le_sound hl h := ⟨VectorTaint.taint.le_sound hl h.1,h.2⟩
  call := VectorTaint.taint.call
  call_sound h hs es eu := by
    have ht := VectorTaint.taint.call_sound h.1 hs es eu
    simp only [isa,call,Option.some.injEq] at es eu
    subst es; subst eu
    exact ⟨ht.1,ht.2,h.2⟩
  ret := VectorTaint.taint.ret
  ret_sound h hs es eu := by
    have ht := VectorTaint.taint.ret_sound h.1 hs es eu
    simp only [isa,ret] at es eu
    split at es <;> [skip; cases es]
    split at eu <;> [skip; cases eu]
    cases es; cases eu
    exact ⟨ht.1,ht.2,h.2⟩
  push := VectorTaint.taint.push
  push_sound h hs es eu := by
    have ht := VectorTaint.taint.push_sound h.1 hs es eu
    exact ⟨ht.1,ht.2,fun name hn=>by rw [push_syms es,push_syms eu]; exact h.2 name hn⟩
  pop := VectorTaint.taint.pop
  pop_sound h hs es eu := by
    have ht := VectorTaint.taint.pop_sound h.1 hs es eu
    exact ⟨ht.1,ht.2,fun name hn=>by rw [pop_syms es,pop_syms eu]; exact h.2 name hn⟩

/-- The step of `analysis` is `step`, for the proofs about it: the kernel
evaluates `stepK`. -/
theorem analysis_step (names : List String) (τ : T) (i : Instr) :
    (analysis names).step τ i = step names τ i :=
  congrFun (congrFun (stepK_eq names) τ) i

end VG.Proof.MlKem.AArch64.Optimized.VectorSymbols

end

/-! # Compositional timing endpoints for optimized public operations -/
@[expose] public section
namespace VG.Proof.MlKem.AArch64.Optimized
open VG VG.AArch64 VG.Impl.MlKem.AArch64

abbrev restSymbols : List String :=
 ["VG_MLKEM_GAMMA","VG_MLKEM16_INTT_ZETAS","VG_MLKEM16_NTT_ZETAS"]

theorem symbol_taint {c : Prog isa} {s u : State} (rs : List Reg)
    (sp : s.sp=u.sp) (regs : ∀r∈rs,s.gpr r=u.gpr r)
    (symbols : ∀name∈restSymbols,s.syms name=u.syms name)
    (hc : ∃h,((VectorSymbols.analysis restSymbols).check (VectorTaint.ofRegs rs) c h).isSome=true)
    {tr ur : List Leak} {t v : State} (et : Exec isa c s tr t) (eu : Exec isa c u ur v) : tr=ur := by
  exact (RelCT.taint (A:=VectorSymbols.analysis restSymbols) (VectorTaint.ofRegs rs)
    (P:=fun a b=>a=s ∧ b=u) (fun a b ⟨ha,hb⟩=>by
      subst a; subst b
      exact ⟨VectorTaint.agree_initial (agree_of sp regs),symbols⟩)
    hc.choose_spec _ _ _ _ _ _ ⟨rfl,rfl⟩ et eu).1

/-- `symbol_taint` for code with indirect calls of one function, checked with
them erased (`Code.eraseI`), for runs that agree on the address of each
function it calls so (`Code.IcallsP`). -/
theorem symbol_taintI {c : Prog isa} {s u : State} (rs : List Reg) {Q : String → Prop}
    (sp : s.sp=u.sp) (regs : ∀r∈rs,s.gpr r=u.gpr r)
    (symbols : ∀name∈restSymbols,s.syms name=u.syms name)
    (called : ∀ n, Q n → s.syms n = u.syms n) (hq : Code.IcallsP Q c)
    (hc : ∃h,((VectorSymbols.analysis restSymbols).check (VectorTaint.ofRegs rs) (Code.eraseI c) h).isSome=true)
    {tr ur : List Leak} {t v : State} (et : Exec isa c s tr t) (eu : Exec isa c u ur v) : tr=ur := by
  obtain ⟨τ', h'⟩ := Option.isSome_iff_exists.mp hc.choose_spec
  exact (AArch64.Taint.check_eraseI_sound (A := VectorSymbols.analysis restSymbols) h'
    ⟨VectorTaint.agree_initial (agree_of sp regs), symbols⟩ called hq et eu).1

/-! ## Pointers kept in memory

A pointer that both runs keep at the same public address (a register they agree on, plus a
constant) holds the same word in both: loaded, it is as public as the registers that address it.
The taint analysis treats every load as secret, so code after such a load is checked from the
loaded register as well (`ld_taint`, `ld_taintI`), given that both runs load the same word. -/

/-- What a one-instruction block leaks: the addresses the instruction reads or writes. -/
theorem block1_leak {i : Instr} {s s' : State} {t : List Leak} (e : Exec isa (.block [i]) s t s') :
    t = (addrs i s).map Leak.addr := by
  cases e with
  | block h =>
    simp only [execBlock] at h
    split at h
    · cases h
    · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2, List.append_nil]

/-- A run of a load: it writes only its register, with the word at its address. -/
theorem ldr_exec {t n : Reg} {off : Nat} {s s' : State} {tr : List Leak}
    (e : Exec isa (.block [.ldr .x t n off]) s tr s') :
    Only [t] s s' ∧ s'.gpr t = s.mem.readW (s.gpr n + BitVec.ofNat 64 off) 64 := by
  cases e with
  | block h =>
    simp only [execBlock] at h
    split at h
    · cases h
    · rename_i s₁ hx
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp only [exec, addr] at hx
      split at hx
      · simp only [Option.bind_some, State.load] at hx
        split at hx
        · simp only [Option.map_some, Option.some.injEq] at hx
          subst hx
          exact ⟨only_write _ _ _ _, by simp [State.write, Mem.readW, Size.bytes, Size.bits]⟩
        · cases hx
      · cases hx

/-- The load of a word both runs agree on: its leak and its result. -/
theorem ld_parts {r b : Reg} {off : Nat} {s u s' u' : State} {ta ua : List Leak}
    (hb : s.gpr b = u.gpr b)
    (word : s.mem.readW (s.gpr b + BitVec.ofNat 64 off) 64 = u.mem.readW (u.gpr b + BitVec.ofNat 64 off) 64)
    (ea : Exec isa (.block [.ldr .x r b off]) s ta s') (fa : Exec isa (.block [.ldr .x r b off]) u ua u') :
    ta = ua ∧ (Only [r] s s' ∧ s'.gpr r = s.mem.readW (s.gpr b + BitVec.ofNat 64 off) 64) ∧
      (Only [r] u u' ∧ u'.gpr r = s.mem.readW (s.gpr b + BitVec.ofNat 64 off) 64) := by
  obtain ⟨os, es⟩ := ldr_exec ea
  obtain ⟨ou, eu⟩ := ldr_exec fa
  refine ⟨?_, ⟨os, es⟩, ⟨ou, by rw [eu, word]⟩⟩
  rw [block1_leak ea, block1_leak fa]
  simp only [addrs, hb]

theorem ld_regs {rs : List Reg} {r : Reg} {s u s' u' : State} {w : BitVec 64}
    (regs : ∀ q ∈ rs, s.gpr q = u.gpr q) (ps : Only [r] s s' ∧ s'.gpr r = w) (pu : Only [r] u u' ∧ u'.gpr r = w) :
    ∀ q ∈ r :: rs, s'.gpr q = u'.gpr q := fun q hq => by
  by_cases e : q = r
  · subst e; rw [ps.2, pu.2]
  · have hq' : q ∉ [r] := fun h => e (List.mem_singleton.mp h)
    rw [ps.1.get q hq', pu.1.get q hq']
    exact regs q ((List.mem_cons.mp hq).resolve_left e)

/-- `symbol_taint` for `c` after a load of a word `w` both runs agree on. -/
theorem ld_taint {c : Prog isa} {s u : State} (rs : List Reg) {r b : Reg} {off : Nat} (hb : b ∈ rs)
    (sp : s.sp=u.sp) (regs : ∀r∈rs,s.gpr r=u.gpr r)
    (symbols : ∀name∈restSymbols,s.syms name=u.syms name)
    (word : s.mem.readW (s.gpr b + BitVec.ofNat 64 off) 64 = u.mem.readW (u.gpr b + BitVec.ofNat 64 off) 64)
    (hc : ∃h,((VectorSymbols.analysis restSymbols).check (VectorTaint.ofRegs (r :: rs)) c h).isSome=true)
    {tr ur : List Leak} {t v : State} (et : Exec isa (.seq (.block [.ldr .x r b off]) c) s tr t)
    (eu : Exec isa (.seq (.block [.ldr .x r b off]) c) u ur v) : tr=ur := by
  obtain ⟨s', ta, tb, rfl, ea, eb⟩ := Paired.seq_parts et
  obtain ⟨u', ua, ub, rfl, fa, fb⟩ := Paired.seq_parts eu
  obtain ⟨l, ps, pu⟩ := ld_parts (regs b hb) word ea fa
  rw [l, symbol_taint (r :: rs) (by rw [ps.1.sp, pu.1.sp, sp]) (ld_regs regs ps pu)
    (fun n hn => by rw [Exec.syms ea, Exec.syms fa]; exact symbols n hn) hc eb fb]

/-- `symbol_taintI` for `c` after a load of a word `w` both runs agree on. -/
theorem ld_taintI {c : Prog isa} {s u : State} (rs : List Reg) {Q : String → Prop} {r b : Reg} {off : Nat}
    (hb : b ∈ rs) (sp : s.sp=u.sp) (regs : ∀r∈rs,s.gpr r=u.gpr r)
    (symbols : ∀name∈restSymbols,s.syms name=u.syms name)
    (called : ∀ n, Q n → s.syms n = u.syms n) (hq : Code.IcallsP Q c)
    (word : s.mem.readW (s.gpr b + BitVec.ofNat 64 off) 64 = u.mem.readW (u.gpr b + BitVec.ofNat 64 off) 64)
    (hc : ∃h,((VectorSymbols.analysis restSymbols).check (VectorTaint.ofRegs (r :: rs)) (Code.eraseI c) h).isSome=true)
    {tr ur : List Leak} {t v : State} (et : Exec isa (.seq (.block [.ldr .x r b off]) c) s tr t)
    (eu : Exec isa (.seq (.block [.ldr .x r b off]) c) u ur v) : tr=ur := by
  obtain ⟨s', ta, tb, rfl, ea, eb⟩ := Paired.seq_parts et
  obtain ⟨u', ua, ub, rfl, fa, fb⟩ := Paired.seq_parts eu
  obtain ⟨l, ps, pu⟩ := ld_parts (regs b hb) word ea fa
  rw [l, symbol_taintI (r :: rs) (by rw [ps.1.sp, pu.1.sp, sp]) (ld_regs regs ps pu)
    (fun n hn => by rw [Exec.syms ea, Exec.syms fa]; exact symbols n hn)
    (fun n hn => by rw [Exec.syms ea, Exec.syms fa]; exact called n hn) hq hc eb fb]

/-- A run of `seqs (A ++ B)`: a run of `seqs A`, then one of `seqs B`. -/
theorem seqs_append_parts {A B : List (Prog isa)} (hA : A ≠ []) (hB : B ≠ []) {s t : State} {tr : List Leak}
    (e : Exec isa (seqs (A ++ B)) s tr t) :
    ∃ m ta tb, tr = ta ++ tb ∧ Exec isa (seqs A) s ta m ∧ Exec isa (seqs B) m tb t := by
  obtain ⟨b, B', rfl⟩ := List.exists_cons_of_ne_nil hB
  induction A generalizing s tr with
  | nil => exact absurd rfl hA
  | cons a A ih =>
    cases A with
    | nil => exact Paired.seq_parts (show Exec isa (.seq a (seqs (b :: B'))) s tr t from e)
    | cons a' A =>
      obtain ⟨m, ta, tb, rfl, ea, eb⟩ :=
        Paired.seq_parts (show Exec isa (.seq a (seqs (a' :: A ++ b :: B'))) s tr t from e)
      obtain ⟨m', tc, td, rfl, ec, ed⟩ := ih (List.cons_ne_nil _ _) eb
      exact ⟨m', ta ++ tc, td, (List.append_assoc _ _ _).symm, Exec.seq ea ec, ed⟩

end VG.Proof.MlKem.AArch64.Optimized
