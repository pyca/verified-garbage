module

public import VerifiedGarbage.Proof.MlKem.AArch64.Optimized.KemMatrixCall
public import VerifiedGarbage.Proof.MlKem.AArch64.Optimized.VectorSymbols
import VerifiedGarbage.Proof.MlKem.AArch64.Optimized.KemMatrixTiming
import VerifiedGarbage.Proof.MlKem.AArch64.Paired.PairTiming
import VerifiedGarbage.Proof.MlKem.AArch64.Paired.BeginTiming
import VerifiedGarbage.Proof.Framework.AArch64.VectorCaller
import VerifiedGarbage.Proof.Framework.AArch64.Syms
public import VerifiedGarbage.Proof.Framework.AArch64.TaintICall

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
