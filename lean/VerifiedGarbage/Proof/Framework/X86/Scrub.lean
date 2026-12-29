module

public import VerifiedGarbage.TCB.X86.Residue
public import VerifiedGarbage.TCB.X86.Target
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.Framework.X86.Call
public import VerifiedGarbage.Impl.Scrub.X86
public import VerifiedGarbage.Proof.Framework.X86.AllocFrame
public import VerifiedGarbage.Proof.Framework.X86.KeepFp
public import VerifiedGarbage.Proof.Framework.X86.ScrubSide
import VerifiedGarbage.Proof.Framework.X86.Exec
import VerifiedGarbage.Proof.Framework.X86.Syms
import VerifiedGarbage.Proof.Framework.X86.Mmx
import VerifiedGarbage.Proof.Framework.X86.Reduce
import VerifiedGarbage.Proof.Framework.X86.RegUpd
import VerifiedGarbage.Proof.Framework.X86.StackScratch
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith

/-!
# Returning without secret residue (x86, 32-bit)

`NoResidue` (`TCB/X86/Residue.lean`) asks that two runs of a function that
agree on its public data and on everything outside its buffers end agreeing
on everything outside the buffers but the result: the registers, the flags
(which must be defined), the XMM and MMX registers, the MMX mode, MXCSR, the
MCDT frames, and the memory outside the buffers.

The calling convention restores `ebx`, `esi`, `edi`, `ebp` and `esp`
(`abiPreserved`). What is left are the registers a callee may change, `eax`,
`ecx` and `edx`, the flags, and `xmm0`–`xmm7`: `tail rb`
(`Impl/Scrub/X86.lean`) sets them to constants, but the `rb` bits of the
result `edx ++ eax`. Every run leaves MXCSR and the MCDT frames as they were
(`Exec.keep`: an MCDT frame's pop restores what its push changed), and a run
of code with no MMX instruction (`Instr.isMmx`: none, nor an MMX frame)
leaves the MMX registers and mode as they were: a function whose code has
one is not covered here (the tail cannot clear the MMX registers, which only
an MMX frame may write, and which the precondition does not allow).

Code that calls nothing and has no frame (`Code.noCalls`) writes memory only
within the regions its state permits (`Exec.regions`), which are the
function's buffers: `scrub rb c` (`Verified.scrub`) returns without secret
residue. Code with calls and frames also writes the stack below `esp`: see
"Code with frames" below (`scrubAll`, `Verified.scrubAll`).

`X86.Scrub.verifiedScrubbed` and `verifiedScrubbedAll` (`ScrubProved.lean`) are
the theorems a registration binds, from these.
-/

@[expose] public section

namespace VG.X86

/-! ## What a run keeps -/

-- `Instr.isMmx` and `noIcall` are in `ScrubSide.lean`, which the variants
-- that callers' cleanups need facts of import without this module.

/-- The functions `c`, and the functions it calls, may call indirectly. -/
def inames : Prog isa → List String
  | .block _ => []
  | .seq a b => inames a ++ inames b
  | .ite _ t e => inames t ++ inames e
  | .loop b _ => inames b
  | .call _ b => inames b
  | .frame _ b _ => inames b
  | .icall _ n b nx => n :: inames b ++ inames nx

/-- Code with no indirect call calls no function indirectly. -/
theorem inames_of_noIcall : ∀ {c : Prog isa}, noIcall c = true → inames c = []
  | .block _, _ => rfl
  | .seq a b, h => by
    simp only [noIcall, Bool.and_eq_true] at h
    simp only [inames, inames_of_noIcall h.1, inames_of_noIcall h.2, List.append_nil]
  | .ite _ t e, h => by
    simp only [noIcall, Bool.and_eq_true] at h
    simp only [inames, inames_of_noIcall h.1, inames_of_noIcall h.2, List.append_nil]
  | .loop b _, h => inames_of_noIcall (c := b) h
  | .call _ b, h => inames_of_noIcall (c := b) h
  | .frame _ b _, h => inames_of_noIcall (c := b) h
  | .icall .., h => by simp [noIcall] at h

/-- The functions the tables `ts` name. -/
def tableFns (ts : List (String × List FnTable)) : List String := ts.flatMap fun t => t.2.flatMap (·.fns)

/-- The code, and the functions it calls, call indirectly only the
functions of the tables `ts`, whose addresses two runs agree on
(`Scrub.tables_pub_fnAddr`). -/
def tablesCall (c : Prog isa) (ts : List (String × List FnTable)) : Bool :=
  (inames c).all fun f => decide (f ∈ tableFns ts)

theorem tablesCall_of_noIcall {c : Prog isa} (h : noIcall c = true) (ts : List (String × List FnTable)) :
    tablesCall c ts = true := by
  simp only [tablesCall, inames_of_noIcall h, List.all_nil]

/-- What an instruction leaves: the unknowns, the MMX mode, MXCSR, the MCDT
frames, and, but for an MMX instruction, the MMX registers. -/
theorem exec_keep {i : Instr} {s s' : State} (h : exec i s = some s') :
    s'.unknowns = s.unknowns ∧ s'.mmx = s.mmx ∧ s'.mxcsr = s.mxcsr ∧ s'.mcdt = s.mcdt ∧
      (i.isMmx = false → s'.mm = s.mm) := by
  cases i with
  | store m r | store8 m r =>
    simp only [reduceExec, State.store32, State.store8] at h
    split at h <;> [skip; cases h]
    cases h; exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  | movdquStore m r =>
    simp only [reduceExec, State.store128] at h
    split at h <;> [skip; cases h]
    cases h; exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  | movqStore m r =>
    simp only [reduceExec, State.store64] at h
    split at h <;> [skip; cases h]
    cases h; exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  | mov d src | movzx8 d src | movdquLoad d src | movqLoad d src =>
    simp only [reduceExec, Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h; exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  | alu op d src =>
    simp only [reduceExec, Taint.execAlu_eq, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, _, _, _, rfl⟩ := h
    split <;> exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  | shift op d n =>
    simp only [reduceExec, execShift] at h
    split at h <;> [skip; cases h]
    cases op <;> simp only [Option.some.injEq] at h <;> subst h <;> exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  | bswap d | mul d =>
    simp only [reduceExec, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  | align _ =>
    simp only [reduceExec, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  | imul3 d r v | movdX d r =>
    simp only [reduceExec, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  | pmuludq d r | pmullw d r | pmulhw d r | movdquTbl d m name ws | movqTbl d m name ws =>
    simp only [reduceExec] at h
    split at h <;> [skip; cases h]
    cases h; exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  | xop op =>
    simp only [reduceExec, Option.some.injEq] at h; subst h
    cases op <;> exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  | mop op =>
    simp only [reduceExec] at h
    rw [MOp.exec_eq h]; exact ⟨rfl, rfl, rfl, rfl, fun h => by simp [Instr.isMmx] at h⟩
  | mmxStore m r =>
    simp only [reduceExec, State.store64] at h
    split at h <;> [skip; cases h]
    split at h <;> [skip; cases h]
    cases h; exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  | symPush _ _ | push _ | pop _ _ | alloc _ | free _ | allocDyn _ _ _ | freeDyn | callr _ | mmxEnter | emms
  | mcdtEnter _ | mcdtLeave =>
    simp only [reduceExec, reduceCtorEq] at h

theorem pushRegs_keep (s : State) (rs : List Reg) :
    (pushRegs s rs).unknowns = s.unknowns ∧ (pushRegs s rs).mm = s.mm ∧ (pushRegs s rs).mmx = s.mmx ∧
      (pushRegs s rs).mxcsr = s.mxcsr ∧ (pushRegs s rs).mcdt = s.mcdt := by
  induction rs generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons x xs ih => exact ih _

theorem popReg_keep (s : State) (d : Reg) (k : Nat) :
    (popReg s d k).unknowns = s.unknowns ∧ (popReg s d k).mm = s.mm ∧ (popReg s d k).mmx = s.mmx ∧
      (popReg s d k).mxcsr = s.mxcsr ∧ (popReg s d k).mcdt = s.mcdt := by
  induction k generalizing s with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | succ k ih => exact ih _

/-- How many of the unknowns a frame's push uses. -/
def pushUk : Instr → Nat
  | .symPush .. => 1
  | _ => 0

/-- What a frame's push leaves: it uses `pushUk i` unknowns, keeps MXCSR,
and, but for an MMX frame's, the MMX registers and mode; it adds a region
of `L` bytes at the head of `wr`, at `esp` unless `L` is a multiple of 4, and
opens an MCDT frame if and only if `L = 9`. -/
theorem push_keep {i : Instr} {s s₁ : State} (h : isa.push i s = some s₁) :
    s₁.unknowns = (fun n => s.unknowns (n + pushUk i)) ∧ s₁.mxcsr = s.mxcsr ∧
      (i.isMmx = false → s₁.mm = s.mm ∧ s₁.mmx = s.mmx) ∧
      ∃ a L, s₁.wr = ⟨a, L⟩ :: s.wr ∧ s₁.mcdt = s.mcdt + (if L = 9 then 1 else 0) ∧
        (L % 4 = 0 ∨ a = (s₁.gpr .esp).setWidth 64) := by
  cases i <;> simp only [isa, push, reduceCtorEq] at h
  case symPush d name =>
    split at h <;> cases h
    exact ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩, _, _, rfl, by
      simp only [show (4 : Nat) ≠ 9 by decide, ite_false, Nat.add_zero]; rfl, .inl rfl⟩
  case mmxEnter =>
    split at h <;> cases h
    exact ⟨rfl, rfl, fun h => by simp [Instr.isMmx] at h, _, _, rfl, by
      simp only [show (0 : Nat) ≠ 9 by decide, ite_false, Nat.add_zero], .inl rfl⟩
  case mcdtEnter d =>
    split at h <;> cases h
    rename_i hc
    exact ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩, _, _, rfl, by simp only [ite_true],
      .inr (by simp only [State.setReg, Ne.symm hc.1, ↓reduceIte])⟩
  case alloc bytes =>
    split at h <;> cases h
    rename_i hc
    exact ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩, _, _, rfl, by
      simp only [show bytes ≠ 9 by omega_using [hc.2.2.1], ite_false, Nat.add_zero]; rfl, .inl hc.2.2.1⟩
  case allocDyn r t m =>
    split at h <;> cases h
    rename_i hc
    exact ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩, _, _, rfl, by
      simp only [show (s.gpr r).toNat ≠ 9 by omega_using [hc.2.2.1], ite_false, Nat.add_zero]; rfl,
      .inl hc.2.2.1⟩
  case push rs =>
    split at h <;> cases h
    obtain ⟨u, m, x, c, d⟩ := pushRegs_keep s rs
    exact ⟨u, c, fun _ => ⟨m, x⟩, _, _, rfl, by
      simp only [show 4 * rs.length ≠ 9 by omega_using [], ite_false, Nat.add_zero]; exact d,
      .inl (by omega_using [])⟩

/-- What a frame's pop leaves: it keeps MXCSR, and, but for an MMX frame's,
the MMX registers and mode; it closes an MCDT frame if and only if the
region at the head of `wr` has `L = 9` bytes, if it is at `esp` unless `L`
is a multiple of 4 (`push_keep`). -/
theorem pop_keep {j : Instr} {s₁ s₂ s' : State} (h : isa.pop j s₁ s₂ = some s') :
    s'.mxcsr = s₂.mxcsr ∧ (j.isMmx = false → s'.mm = s₂.mm ∧ s'.mmx = s₂.mmx) ∧
      ∀ a L, s₁.wr.head? = some ⟨a, L⟩ → (L % 4 = 0 ∨ a = (s₁.gpr .esp).setWidth 64) →
        s'.mcdt = s₂.mcdt - (if L = 9 then 1 else 0) := by
  cases j <;> simp only [isa, pop, reduceCtorEq] at h
  case emms =>
    split at h <;> cases h
    rename_i hc
    refine ⟨rfl, fun h => by simp [Instr.isMmx] at h, fun a L hL _ => ?_⟩
    rw [hc.2.2.2, Option.some.injEq, Region.mk.injEq] at hL
    simp [← hL.2]
  case mcdtLeave =>
    split at h <;> cases h
    rename_i hc
    refine ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun a L hL _ => ?_⟩
    rw [hc.2.2.2.1, Option.some.injEq, Region.mk.injEq] at hL
    simp [← hL.2]
  case free bytes =>
    split at h <;> cases h
    rename_i hc
    refine ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun a L hL _ => ?_⟩
    rw [hc.2.2.2.2.2, Option.some.injEq, Region.mk.injEq] at hL
    simp only [← hL.2, show bytes ≠ 9 by omega_using [hc.2.2.1], ite_false, Nat.sub_zero]
    rfl
  case pop r k =>
    split at h <;> cases h
    rename_i hc
    obtain ⟨u, m, x, c, d⟩ := popReg_keep s₂ r k
    refine ⟨c, fun _ => ⟨m, x⟩, fun a L hL _ => ?_⟩
    rw [hc.2.2.2.2, Option.some.injEq, Region.mk.injEq] at hL
    simp only [← hL.2, show 4 * k ≠ 9 by omega_using [], ite_false, Nat.sub_zero]
    exact d
  case freeDyn =>
    cases hd : s₁.wr.head? with
    | none => simp only [hd, reduceCtorEq] at h
    | some f =>
      obtain ⟨b, v⟩ := f
      simp only [hd] at h
      split at h <;> cases h
      rename_i hc
      refine ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun a L hL hL' => ?_⟩
      rw [Option.some.injEq, Region.mk.injEq] at hL
      obtain ⟨rfl, rfl⟩ := hL
      have h9 : v ≠ 9 := fun e => by
        rcases hL' with hL' | hL'
        · omega_using [hL', e]
        · exact setWidth_add4_ne _ (hc.1.symm.trans hL')
      simp only [h9, ite_false, Nat.sub_zero]
      rfl

/-- A frame's pop uses the unknowns of half the bytes it moves `esp` by,
the `n` of `pop_eq`. -/
theorem pop_unknowns {j : Instr} {s₁ s₂ s' : State} (h : isa.pop j s₁ s₂ = some s') :
    ∃ n l, l + popOff j ≤ n ∧ n < l + popOff j + 4 ∧
      (popOff j = 0 ∧ n % 4 = 0 ∨ popOff j ≠ 0 ∧ n = l + popOff j) ∧
      s₁.wr.head? = some ⟨(s₁.gpr .esp + BitVec.ofNat 32 (popOff j)).setWidth 64, l⟩ ∧
      s'.unknowns = fun m => s₂.unknowns (m + n / 2) := by
  cases j <;> simp only [isa, pop, reduceCtorEq, popOff, BitVec.add_zero, Nat.add_zero,
    true_and, false_and, false_or] at h ⊢
  case emms =>
    split at h <;> cases h
    rename_i hc
    exact ⟨0, 0, by omega_using [], by omega_using [], by omega_using [], hc.2.2.2, rfl⟩
  case mcdtLeave =>
    split at h <;> cases h
    rename_i hc
    exact ⟨12, 9, by omega_using [], by omega_using [], by omega_using [], hc.2.2.2.1, rfl⟩
  case pop d k =>
    split at h <;> cases h
    rename_i hc
    refine ⟨4 * k, 4 * k, by omega_using [], by omega_using [], by omega_using [], hc.2.2.2.2, ?_⟩
    rw [show 4 * k / 2 = 2 * k by omega_using []]
  case free bytes =>
    split at h <;> cases h
    rename_i hc
    exact ⟨bytes, bytes, by omega_using [], by omega_using [], by omega_using [hc.2.2.1], hc.2.2.2.2.2, rfl⟩
  case freeDyn =>
    cases hd : s₁.wr.head? with
    | none => simp only [hd, reduceCtorEq] at h
    | some f =>
      obtain ⟨b, v⟩ := f
      simp only [hd] at h
      split at h <;> cases h
      rename_i hc
      exact ⟨v + 4, v, by omega_using [], by omega_using [], ⟨by decide, rfl⟩, by rw [hc.1]; rfl, rfl⟩

/-- A frame uses, in its pop, the unknowns of half the bytes its push moved
`esp` by. -/
theorem frame_unknowns {i j : Instr} {s s₁ s₂ s' : State} (hp : isa.push i s = some s₁)
    (hq : isa.pop j s₁ s₂ = some s') :
    s'.unknowns = fun m => s₂.unknowns (m + (s.gpr .esp - s₁.gpr .esp).toNat / 2) := by
  obtain ⟨k, l, hl₁, hl₂, hl₃, -, w₁, -, e₁, hk⟩ := push_eq hp
  obtain ⟨n, l', hl₁', hl₂', hl₃', h₃, hu⟩ := pop_unknowns hq
  have hn := frame_off hl₁ hl₂ hl₃ hl₁' hl₂' hl₃' w₁ h₃
  have hd : (s.gpr .esp - s₁.gpr .esp).toNat = 4 * k := by
    rw [e₁, BitVec.sub_eq_iff_eq_add.mpr (by rw [BitVec.add_comm, BitVec.sub_add_cancel]),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hk, (s.gpr Reg.esp).isLt])]
  rw [hu, hd, hn]

/-- Two pushes of the same instruction from the same `esp` that leak the
same addresses move it to the same place. -/
theorem push_esp_addrs {i : Instr} {s s' s₁ s₁' : State} (h : isa.push i s = some s₁)
    (h' : isa.push i s' = some s₁') (hs : s.gpr .esp = s'.gpr .esp)
    (ha : (isa.addrs i s).map Leak.addr = (isa.addrs i s').map Leak.addr) :
    s₁.gpr .esp = s₁'.gpr .esp := by
  cases i <;> simp only [isa, push, reduceCtorEq] at h h' <;> split at h <;> cases h <;>
    split at h' <;> cases h'
  case allocDyn r _ _ _ _ =>
    change [Leak.addr ((s.gpr .esp - (s.gpr r + 4)).setWidth 64)] =
      [Leak.addr ((s'.gpr .esp - (s'.gpr r + 4)).setWidth 64)] at ha
    simp only [List.cons.injEq, Leak.addr.injEq, and_true] at ha
    have ha' := congrArg (BitVec.setWidth 32) ha
    simp only [BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide), BitVec.setWidth_eq] at ha'
    simp only [State.setReg, ite_true]
    rw [BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.setWidth_eq]
    exact ha'
  case symPush d _ hc _ =>
    simp only [State.setReg, Ne.symm hc.1, ↓reduceIte, hs]
  case mcdtEnter d hc _ =>
    simp only [State.setReg, Ne.symm hc.1, ↓reduceIte, hs]
  case alloc =>
    simp only [State.setReg, ite_true, hs]
  case push rs _ _ =>
    show (pushRegs s rs).gpr .esp = (pushRegs s' rs).gpr .esp
    rw [(pushRegs_eq s rs).2.2.1, (pushRegs_eq s' rs).2.2.1, hs]
  case mmxEnter => exact hs

theorem ret_keep {s₁ s₂ s' : State} (h : isa.ret s₁ s₂ = some s') :
    s'.unknowns = s₂.unknowns ∧ s'.mm = s₂.mm ∧ s'.mmx = s₂.mmx ∧ s'.mxcsr = s₂.mxcsr ∧
      s'.mcdt = s₂.mcdt ∧ s'.mem = s₂.mem := by
  simp only [isa, ret] at h; split at h <;> cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every run of code with no MMX instruction leaves the MMX registers and
mode, MXCSR and the MCDT frames as they were. -/
theorem Exec.keep {c : Prog isa} {s s' : State} {t : List Leak} (h : Exec isa c s t s')
    (hm : ∀ i ∈ instrs c, i.isMmx = false) :
    s'.mm = s.mm ∧ s'.mmx = s.mmx ∧ s'.mxcsr = s.mxcsr ∧ s'.mcdt = s.mcdt := by
  induction h with
  | block h =>
    have e := execBlock_keep (fun s : State => (s.mm, s.mmx, s.mxcsr, s.mcdt))
      (ok := fun i : Instr => i.isMmx = false) (fun hi he => by
        obtain ⟨-, x, c, d, m⟩ := exec_keep he
        simp only [m hi, x, c, d]) hm h
    simp only [Prod.mk.injEq] at e
    exact e
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨a, b, c, d⟩ := ih₁ fun i hi => hm i (List.mem_append_left _ hi)
    obtain ⟨a', b', c', d'⟩ := ih₂ fun i hi => hm i (List.mem_append_right _ hi)
    exact ⟨a'.trans a, b'.trans b, c'.trans c, d'.trans d⟩
  | iteT _ _ ih => exact ih fun i hi => hm i (List.mem_append_left _ hi)
  | iteF _ _ ih => exact ih fun i hi => hm i (List.mem_append_right _ hi)
  | loopExit _ _ ih => exact ih hm
  | loopNext _ _ _ ih₁ ih₂ =>
    obtain ⟨a, b, c, d⟩ := ih₁ hm
    obtain ⟨a', b', c', d'⟩ := ih₂ hm
    exact ⟨a'.trans a, b'.trans b, c'.trans c, d'.trans d⟩
  | call k _ q ih =>
    rw [call_callEntry, Option.some.injEq] at k; subst k
    obtain ⟨a, b, c, d⟩ := ih hm
    obtain ⟨-, a', b', c', d', -⟩ := ret_keep q
    exact ⟨a'.trans a, b'.trans b, c'.trans c, d'.trans d⟩
  | icall _ k _ q ih =>
    rw [call_callEntry, Option.some.injEq] at k; subst k
    obtain ⟨a, b, c, d⟩ := ih fun i hi => hm i (List.mem_cons_of_mem _ (List.mem_append_left _ hi))
    obtain ⟨-, a', b', c', d', -⟩ := ret_keep q
    exact ⟨a'.trans a, b'.trans b, c'.trans c, d'.trans d⟩
  | icallNext _ _ _ ih => exact ih fun i hi => hm i (List.mem_cons_of_mem _ (List.mem_append_right _ hi))
  | @frame i j _ s₀ s₁ s₂ _ _ p _ q ih =>
    have hi : i.isMmx = false := hm i (by simp [instrs])
    have hj : j.isMmx = false := hm j (by simp [instrs])
    obtain ⟨a, b, c, d⟩ := ih fun k hk => hm k (by simp [instrs, hk])
    obtain ⟨-, pc, pm, A, L, pw, pd, pa⟩ := push_keep p
    obtain ⟨qc, qm, qd⟩ := pop_keep q
    have qd' := qd A L (by rw [pw]; rfl) pa
    refine ⟨((qm hj).1.trans a).trans (pm hi).1, ((qm hj).2.trans b).trans (pm hi).2,
      (qc.trans c).trans pc, ?_⟩
    rw [qd', d, pd]
    omega_using []

/-! ### Runs with the same trace use the same unknowns

The trace of a run records each branch it takes, and each instruction
leaks a number of addresses fixed by the instruction, so two runs of code
that leak the same trace take the same path: they make the same calls and
push and pop the same frames, and so use the same number of the state's
unknowns (`Exec.path`). An indirect call's trace has the address it calls,
so two runs whose functions called indirectly (`inames`) have the same
addresses in both call the same function there, as on RISC-V
(`RISCV64.Scrub.Exec.unknowns_agree`). Two runs that start with the same
unknowns therefore end with the same unknowns, which a proof that a
function returns without secret residue needs when what a release leaves
in a frame depends on them. -/

/-- How many addresses an instruction leaks depends on the instruction alone. -/
theorem addrs_length (i : Instr) (s s' : State) : (addrs i s).length = (addrs i s').length := by
  cases i <;> (try cases ‹Src›) <;> (try cases ‹MOp›) <;> (try cases ‹MSrc›) <;>
    simp [addrs, srcAddrs, MOp.addrs, MSrc.addrs]

theorem execBlock_path : ∀ {is : List Instr} {s₁ s₂ s₁' s₂' : State} {t₁ t₂ : List Leak},
    execBlock isa is s₁ = some (s₁', t₁) → execBlock isa is s₂ = some (s₂', t₂) →
    t₁.length = t₂.length ∧ (s₁.unknowns = s₂.unknowns → s₁'.unknowns = s₂'.unknowns)
  | [], _, _, _, _, _, _, h₁, h₂ => by
    simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at h₁ h₂
    obtain ⟨rfl, rfl⟩ := h₁; obtain ⟨rfl, rfl⟩ := h₂
    exact ⟨rfl, id⟩
  | i :: is, s₁, s₂, s₁', s₂', t₁, t₂, h₁, h₂ => by
    simp only [execBlock] at h₁ h₂
    split at h₁
    · cases h₁
    · rename_i u₁ e₁
      split at h₂
      · cases h₂
      · rename_i u₂ e₂
        obtain ⟨⟨v₁, r₁⟩, k₁, q₁⟩ := Option.map_eq_some_iff.mp h₁
        obtain ⟨⟨v₂, r₂⟩, k₂, q₂⟩ := Option.map_eq_some_iff.mp h₂
        cases q₁; cases q₂
        obtain ⟨hl, hu⟩ := execBlock_path k₁ k₂
        refine ⟨?_, fun h => hu ?_⟩
        · simp only [List.length_append, List.length_map, hl]
          rw [show (isa.addrs i s₁).length = (isa.addrs i s₂).length from addrs_length i s₁ s₂]
        · rw [(exec_keep e₁).1, (exec_keep e₂).1, h]

theorem callAddrs_map (s : State) : (isa.callAddrs s).map Leak.addr = [.addr ((s.gpr .esp - 4).setWidth 64)] :=
  rfl

theorem retAddrs_map (s : State) : (isa.retAddrs s).map Leak.addr = [.addr ((s.gpr .esp).setWidth 64)] :=
  rfl

/-- A run keeps the addresses of the functions. -/
theorem Exec.fnAddr {c : Prog isa} {s s' : State} {t : List Leak} (h : Exec isa c s t s') (n : String) :
    isa.fnAddr s' n = isa.fnAddr s n := by
  show (s'.syms n).setWidth 64 = (s.syms n).setWidth 64
  rw [Exec.syms h]

/-- The trace of an indirect call: the addresses its instruction reads, then
the address it calls. -/
theorem icall_trace {i : Instr} {n : String} {b nx : Prog isa} {s s' : State} {t : List Leak}
    (e : Exec isa (.icall i n b nx) s t s') :
    ∃ a rest, isa.icall i s = some a ∧ t = (isa.addrs i s).map .addr ++ .addr a :: rest := by
  generalize hc : (Code.icall i n b nx : Prog isa) = c at e
  induction e generalizing n b nx with
  | icall h₁ _ _ _ => cases hc; exact ⟨_, _, h₁, rfl⟩
  | icallNext _ _ _ ih => cases hc; exact ih rfl
  | _ => cases hc

/-- Two runs of code from states with the same unknowns, whose functions
called indirectly (`inames`) have the same addresses, and whose traces agree
up to what follows them, have the same trace and end with the same
unknowns. -/
theorem Exec.path {c : Prog isa} {s₁ s₁' : State} {t₁ : List Leak} (e₁ : Exec isa c s₁ t₁ s₁') :
    ∀ {s₂ s₂' : State} {t₂ r₁ r₂ : List Leak}, Exec isa c s₂ t₂ s₂' → NoSp c → s₁.gpr .esp = s₂.gpr .esp →
      (∀ n ∈ inames c, isa.fnAddr s₁ n = isa.fnAddr s₂ n) →
      t₁ ++ r₁ = t₂ ++ r₂ → s₁.unknowns = s₂.unknowns → t₁ = t₂ ∧ s₁'.unknowns = s₂'.unknowns := by
  induction e₁ with
  | block h =>
    intro s₂ s₂' t₂ r₁ r₂ e₂ _ _ _ ht hu
    cases e₂ with
    | block h' =>
      obtain ⟨hl, hk⟩ := execBlock_path h h'
      exact ⟨(List.append_inj ht hl).1, hk hu⟩
  | seq x₁ _ ih₁ ih₂ =>
    intro s₂ s₂' t₂ r₁ r₂ e₂ hc hsp hf ht hu
    cases e₂ with
    | seq a b =>
      simp only [List.append_assoc] at ht
      have hc₁ : NoSp _ := fun i hi => hc i (List.mem_append_left _ hi)
      obtain ⟨rfl, hm⟩ := ih₁ a hc₁ hsp (fun n hn => hf n (List.mem_append_left _ hn)) ht hu
      obtain ⟨rfl, he⟩ := ih₂ b (fun i hi => hc i (List.mem_append_right _ hi))
        (by rw [Exec.gpr hc₁ x₁, Exec.gpr hc₁ a, hsp]) (fun n hn => (Exec.fnAddr x₁ n).trans
        ((hf n (List.mem_append_right _ hn)).trans (Exec.fnAddr a n).symm)) (List.append_cancel_left ht) hm
      exact ⟨rfl, he⟩
  | iteT _ _ ih =>
    intro s₂ s₂' t₂ r₁ r₂ e₂ hc hsp hf ht hu
    cases e₂ with
    | iteT _ b =>
      simp only [List.cons_append, List.cons.injEq, true_and] at ht
      obtain ⟨rfl, he⟩ := ih b (fun i hi => hc i (List.mem_append_left _ hi)) hsp
        (fun n hn => hf n (List.mem_append_left _ hn)) ht hu
      exact ⟨rfl, he⟩
    | iteF _ b => simp at ht
  | iteF _ _ ih =>
    intro s₂ s₂' t₂ r₁ r₂ e₂ hc hsp hf ht hu
    cases e₂ with
    | iteT _ b => simp at ht
    | iteF _ b =>
      simp only [List.cons_append, List.cons.injEq, true_and] at ht
      obtain ⟨rfl, he⟩ := ih b (fun i hi => hc i (List.mem_append_right _ hi)) hsp
        (fun n hn => hf n (List.mem_append_right _ hn)) ht hu
      exact ⟨rfl, he⟩
  | loopExit _ _ ih =>
    intro s₂ s₂' t₂ r₁ r₂ e₂ hc hsp hf ht hu
    cases e₂ with
    | loopExit b _ =>
      simp only [List.append_assoc] at ht
      obtain ⟨rfl, he⟩ := ih b hc hsp hf ht hu
      exact ⟨rfl, he⟩
    | loopNext b _ _ =>
      simp only [List.append_assoc, List.cons_append] at ht
      obtain ⟨rfl, -⟩ := ih b hc hsp hf ht hu
      simp at ht
  | @loopNext body _ _ _ _ _ _ x₁ _ _ ih₁ ih₂ =>
    intro s₂ s₂' t₂ r₁ r₂ e₂ hc hsp hf ht hu
    cases e₂ with
    | loopExit b _ =>
      simp only [List.append_assoc, List.cons_append] at ht
      obtain ⟨rfl, -⟩ := ih₁ b hc hsp hf ht hu
      simp at ht
    | loopNext b _ l =>
      simp only [List.append_assoc, List.cons_append] at ht
      obtain ⟨rfl, hm⟩ := ih₁ b hc hsp hf ht hu
      simp only [List.append_cancel_left_eq, List.cons.injEq, true_and] at ht
      obtain ⟨rfl, he⟩ := ih₂ l hc (by rw [Exec.gpr (c := body) hc x₁, Exec.gpr (c := body) hc b, hsp]) (fun n hn => (Exec.fnAddr x₁ n).trans ((hf n hn).trans (Exec.fnAddr b n).symm))
        ht hm
      exact ⟨rfl, he⟩
  | call k _ q ih =>
    intro s₂ s₂' t₂ r₁ r₂ e₂ hc hsp hf ht hu
    cases e₂ with
    | call k' b q' =>
      rw [call_callEntry, Option.some.injEq] at k k'
      subst k k'
      rw [callAddrs_map, retAddrs_map, callAddrs_map, retAddrs_map] at ht ⊢
      simp only [List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at ht ⊢
      obtain ⟨ha, ht⟩ := ht
      obtain ⟨rfl, hm⟩ := ih b hc (by simp only [State.callEntry, State.setReg, ite_true, hsp]) hf ht
        (by simp only [State.callEntry, hu])
      have hb := List.append_cancel_left ht
      simp only [List.cons.injEq] at hb
      refine ⟨?_, by rw [(ret_keep q).1, (ret_keep q').1, hm]⟩
      simp only [ha, hb.1, and_self]
  | @frame _ _ _ s₀ _ _ _ _ p _ q ih =>
    intro s₂ s₂' t₂ r₁ r₂ e₂ hc hsp hf ht hu
    cases e₂ with
    | frame p' b q' =>
      simp only [List.append_assoc] at ht
      obtain ⟨ha, ht⟩ := List.append_inj ht (by simp only [List.length_map]; exact addrs_length _ _ _)
      have hsp₁ := push_esp_addrs p p' hsp ha
      obtain ⟨rfl, hm⟩ := ih b (fun x hx => hc x (by simp [instrs, hx])) hsp₁ (fun n hn => by
          show (_ : BitVec 32).setWidth 64 = (_ : BitVec 32).setWidth 64
          rw [push_syms p, push_syms p']; exact hf n hn)
        ht (by rw [(push_keep p).1, (push_keep p').1, hu])
      have ht' := List.append_cancel_left ht
      obtain ⟨hb, -⟩ := List.append_inj ht' (by simp only [List.length_map]; exact addrs_length _ _ _)
      rw [ha, hb]
      exact ⟨rfl, by rw [frame_unknowns p q, frame_unknowns p' q', hm, hsp, hsp₁]⟩
  | @icall i _ _ _ s₀ _ s₂ _ _ hi₁ k _ q ih =>
    intro s₀' s₂' t₂ r₁ r₂ e₂ hc hsp hf ht hu
    have hn := hf _ (List.mem_cons_self ..)
    cases e₂ with
    | icall hi₂ k' b q' =>
      rw [call_callEntry, Option.some.injEq] at k k'
      subst k k'
      rw [callAddrs_map, retAddrs_map, callAddrs_map, retAddrs_map] at ht ⊢
      simp only [List.cons_append, List.nil_append, List.append_assoc] at ht ⊢
      obtain ⟨h₀, ht⟩ := List.append_inj ht (by simp only [List.length_map]; exact addrs_length _ _ _)
      simp only [List.cons.injEq] at ht
      obtain ⟨hf₀, hc₀, ht⟩ := ht
      obtain ⟨rfl, hm⟩ := ih b (fun i hi => hc i (List.mem_cons_of_mem _ (List.mem_append_left _ hi)))
        (by simp only [State.callEntry, State.setReg, ite_true, hsp])
        (fun n hn => hf n (List.mem_cons_of_mem _ (List.mem_append_left _ hn))) ht
        (by simp only [State.callEntry, hu])
      have hb := List.append_cancel_left ht
      simp only [List.cons.injEq] at hb
      refine ⟨?_, by rw [(ret_keep q).1, (ret_keep q').1, hm]⟩
      rw [h₀, hf₀, hc₀, hb.1]
    | icallNext hi₂ hne₂ x₂ =>
      exfalso
      obtain ⟨a₂, rest, hi₂', ht₂⟩ := icall_trace x₂
      rw [hi₂] at hi₂'; cases hi₂'
      rw [ht₂] at ht
      simp only [List.append_assoc, List.cons_append] at ht
      obtain ⟨-, ht⟩ := List.append_inj ht (by simp only [List.length_map]; exact addrs_length _ _ _)
      simp only [List.cons.injEq, Leak.addr.injEq] at ht
      apply hne₂
      rw [← ht.1]; exact hn
  | icallNext hi₁ hne₁ x₁ ih =>
    intro s₂ s₂' t₂ r₁ r₂ e₂ hc hsp hf ht hu
    cases e₂ with
    | icallNext hi₂ hne₂ x₂ =>
      exact ih x₂ (fun i hi => hc i (List.mem_cons_of_mem _ (List.mem_append_right _ hi))) hsp
        (fun m hm => hf m (List.mem_cons_of_mem _ (List.mem_append_right _ hm))) ht hu
    | icall hi₂ k₂ b₂ q₂ =>
      exfalso
      obtain ⟨a₁, rest, hi₁', ht₁⟩ := icall_trace x₁
      rw [hi₁] at hi₁'; cases hi₁'
      rw [ht₁] at ht
      simp only [List.append_assoc, List.cons_append] at ht
      obtain ⟨-, ht⟩ := List.append_inj ht (by simp only [List.length_map]; exact addrs_length _ _ _)
      simp only [List.cons.injEq, Leak.addr.injEq] at ht
      apply hne₁
      rw [ht.1]; exact (hf _ (List.mem_cons_self ..)).symm

/-- No instruction writes `esp` (`NoSp`) if `writesSp` holds of none
(`Artifact.spSafe`). -/
theorem noSp_of_all {c : Prog isa} (h : c.all (fun i => !isa.writesSp i) = true) : NoSp c := by
  have hall : ∀ i ∈ instrs c, isa.writesSp i = false := by
    induction c with
    | block is => simpa [Code.all, instrs, List.all_eq_true] using h
    | seq a b iha ihb =>
      simp only [Code.all, Bool.and_eq_true] at h
      intro i hi; simp only [instrs, List.mem_append] at hi
      exact hi.elim (iha h.1 i) (ihb h.2 i)
    | ite _ t e iht ihe =>
      simp only [Code.all, Bool.and_eq_true] at h
      intro i hi; simp only [instrs, List.mem_append] at hi
      exact hi.elim (iht h.1 i) (ihe h.2 i)
    | loop b _ ih => exact ih h
    | call _ b ih => exact ih h
    | frame i' b j ih =>
      simp only [Code.all, Bool.and_eq_true, Bool.not_eq_true'] at h
      intro i hi
      simp only [instrs, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | hi | rfl
      · exact h.1.1
      · exact ih h.1.2 i hi
      · exact h.2
    | icall i' _ b n ihb ihn =>
      simp only [Code.all, Bool.and_eq_true, Bool.not_eq_true'] at h
      intro i hi; simp only [instrs, List.cons_append, List.mem_cons, List.mem_append] at hi
      rcases hi with rfl | hi | hi
      · exact h.1.1
      · exact ihb h.1.2 i hi
      · exact ihn h.2 i hi
  intro i hi
  have := hall i hi
  cases i <;> first | exact this | rfl

end VG.X86

namespace VG.X86.Scrub

open VG.Impl.Scrub.X86

/-- A result on x86 is of 0, 32 or 64 bits. -/
theorem retBits_cases (sig : Sig) : sig.retBits 32 = 0 ∨ sig.retBits 32 = 32 ∨ sig.retBits 32 = 64 := by
  unfold Sig.retBits
  cases sig.ret with
  | none => exact .inl rfl
  | some ty => cases ty <;> simp [IntTy.bits]

theorem append_shr32 (a : BitVec 32) : (0#32 ++ a) >>> 32 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  have := a.isLt
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_append, BitVec.toNat_ofNat, Nat.zero_mod,
    Nat.zero_shiftLeft, Nat.zero_or, Nat.shiftRight_eq_div_pow]
  omega

theorem append_low32 (a b : BitVec 32) :
    BitVec.setWidth 32 (0#32 ++ a) = BitVec.setWidth 32 (b ++ a) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_append]
  simp only [hi, decide_true, Bool.true_and, ↓reduceIte]

theorem shr64 (x : BitVec 64) : x >>> 64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.zero_mod, Nat.shiftRight_eq_div_pow]
  omega

/-- What `tail rb` leaves from `u`. -/
structure TailOk (rb : Nat) (u u' : State) : Prop where
  mem : u'.mem = u.mem
  rd : u'.rd = u.rd
  wr : u'.wr = u.wr
  unknowns : u'.unknowns = u.unknowns
  mm : u'.mm = u.mm
  mmx : u'.mmx = u.mmx
  mxcsr : u'.mxcsr = u.mxcsr
  mcdt : u'.mcdt = u.mcdt
  gpr : ∀ r, r ≠ .eax → r ≠ .ecx → r ≠ .edx → u'.gpr r = u.gpr r
  ecx : u'.gpr .ecx = 0
  cf : u'.cf = some false
  zf : u'.zf = some true
  sf : u'.sf = some false
  of : u'.of = some false
  xmm : ∀ x, u'.xmm x = 0
  hi : (u'.gpr .edx ++ u'.gpr .eax) >>> rb = 0
  lo : (u'.gpr .edx ++ u'.gpr .eax).setWidth rb = (u.gpr .edx ++ u.gpr .eax).setWidth rb

theorem TailOk.flags {rb : Nat} {u u' : State} (h : TailOk rb u u') : FlagsDefined u' := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [h.cf, h.zf, h.sf, h.of]

/-- What the tail does after `retFix`: `TailOk`, but for the result's registers. -/
theorem clear_run (u : State) :
    ∃ u', execBlock isa (.alu .xor .ecx (.reg .ecx) :: clearXmm) u = some (u', []) ∧
      (u'.mem = u.mem ∧ u'.rd = u.rd ∧ u'.wr = u.wr ∧ u'.unknowns = u.unknowns ∧ u'.mm = u.mm ∧ u'.mmx = u.mmx ∧
        u'.mxcsr = u.mxcsr ∧ u'.mcdt = u.mcdt) ∧
      (∀ r, r ≠ .ecx → u'.gpr r = u.gpr r) ∧ u'.gpr .ecx = 0 ∧
      (u'.cf = some false ∧ u'.zf = some true ∧ u'.sf = some false ∧ u'.of = some false) ∧ ∀ x, u'.xmm x = 0 := by
  refine ⟨_, by simp [clearXmm, execBlock, isa, reduceExec, readSrc, Taint.execAlu_eq,
    Taint.aluOut, Taint.writes, XOp.exec, XBinOp.eval, addrs, srcAddrs]; rfl, ?_⟩
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun r h1 => ?_, ?_, ⟨rfl, ?_, ?_, rfl⟩, fun x => ?_⟩
  · simp [State.setXmm, State.setReg, arithFlags, State.setFlags, h1]
  · simp [State.setXmm, State.setReg, arithFlags, State.setFlags]
  · simp [State.setXmm, State.setReg, arithFlags, State.setFlags]
  · simp [State.setXmm, State.setReg, arithFlags, State.setFlags]
  · cases x <;> simp [State.setXmm, State.setReg, arithFlags, State.setFlags]

theorem execBlock_movImm (d : Reg) (n : BitVec 32) (is : List Instr) (u : State) :
    execBlock isa (.mov d (.imm n) :: is) u = execBlock isa is (u.setReg d n) := by
  simp only [execBlock, isa, reduceExec, readSrc, addrs, srcAddrs, Option.map_some, List.map_nil,
    List.nil_append]
  cases execBlock isa is (u.setReg d n) <;> rfl

/-- `tail rb` leaks nothing, and leaves what `TailOk` says. -/
theorem tail_run {rb : Nat} (hrb : rb = 0 ∨ rb = 32 ∨ rb = 64) (u : State) :
    ∃ u', execBlock isa (tail rb) u = some (u', []) ∧ TailOk rb u u' := by
  rcases hrb with rfl | rfl | rfl
  · obtain ⟨u', e, ⟨m, rd, wr, uk, mm, mx, cs, mc⟩, g, c, ⟨cf, zf, sf, of⟩, x⟩ :=
      clear_run ((u.setReg .eax 0).setReg .edx 0)
    refine ⟨u', ?_, m, rd, wr, uk, mm, mx, cs, mc, fun r h0 h1 h2 => ?_, c, cf, zf, sf, of, x, ?_,
      (BitVec.eq_nil _).trans (BitVec.eq_nil _).symm⟩
    · show execBlock isa (.mov .eax (.imm 0) :: .mov .edx (.imm 0) :: _) u = _
      rw [execBlock_movImm, execBlock_movImm]; exact e
    · rw [g r h1, RegUpd.gpr_setReg_of_ne _ _ h2, RegUpd.gpr_setReg_of_ne _ _ h0]
    · rw [g .eax (by decide), g .edx (by decide), RegUpd.gpr_setReg_self, RegUpd.gpr_setReg_of_ne _ _ (by decide),
        RegUpd.gpr_setReg_self]
      rfl
  · obtain ⟨u', e, ⟨m, rd, wr, uk, mm, mx, cs, mc⟩, g, c, ⟨cf, zf, sf, of⟩, x⟩ := clear_run (u.setReg .edx 0)
    have ea : u'.gpr .eax = u.gpr .eax := by rw [g .eax (by decide), RegUpd.gpr_setReg_of_ne _ _ (by decide)]
    have ed : u'.gpr .edx = 0 := by rw [g .edx (by decide), RegUpd.gpr_setReg_self]
    refine ⟨u', ?_, m, rd, wr, uk, mm, mx, cs, mc, fun r h0 h1 h2 => ?_, c, cf, zf, sf, of, x, ?_, ?_⟩
    · show execBlock isa (.mov .edx (.imm 0) :: _) u = _
      rw [execBlock_movImm]; exact e
    · rw [g r h1, RegUpd.gpr_setReg_of_ne _ _ h2]
    · rw [ea, ed]; simpa using append_shr32 _
    · rw [ea, ed]; simpa using append_low32 _ _
  · obtain ⟨u', e, ⟨m, rd, wr, uk, mm, mx, cs, mc⟩, g, c, ⟨cf, zf, sf, of⟩, x⟩ := clear_run u
    refine ⟨u', e, m, rd, wr, uk, mm, mx, cs, mc, fun r _ h1 _ => g r h1, c, cf, zf, sf, of, x, shr64 _, ?_⟩
    rw [g .eax (by decide), g .edx (by decide)]

/-- The callee-saved registers are none of those the tail sets. -/
theorem saved_ne {r : Reg} (h : r ∈ calleeSaved) : r ≠ .eax ∧ r ≠ .ecx ∧ r ≠ .edx := by
  revert h; cases r <;> decide

/-- A register a callee may change, other than the result's, is `ecx`. -/
theorem saved_or_ecx (r : Reg) (h0 : r ≠ .eax) (h2 : r ≠ .edx) : r = .ecx ∨ r ∈ calleeSaved := by
  revert h0 h2; cases r <;> decide

/-- What a scrubbed run leaves, from `s`: the regions and the callee-saved
registers as they were, constants in `ecx`, the flags and the XMM registers,
zero above the result's `rb` bits, and the MMX registers and mode, MXCSR and
the MCDT frames as they were. -/
structure Ends (rb : Nat) (s u : State) : Prop where
  rd : u.rd = s.rd
  wr : u.wr = s.wr
  saved : ∀ r ∈ calleeSaved, u.gpr r = s.gpr r
  ecx : u.gpr .ecx = 0
  cf : u.cf = some false
  zf : u.zf = some true
  sf : u.sf = some false
  of : u.of = some false
  xmm : ∀ x, u.xmm x = 0
  hi : (u.gpr .edx ++ u.gpr .eax) >>> rb = 0
  mm : u.mm = s.mm
  mmx : u.mmx = s.mmx
  mxcsr : u.mxcsr = s.mxcsr
  mcdt : u.mcdt = s.mcdt

theorem Ends.of_tail {rb : Nat} {s w u : State} (ht : TailOk rb w u) (hrd : w.rd = s.rd)
    (hwr : w.wr = s.wr) (hs : ∀ r ∈ calleeSaved, w.gpr r = s.gpr r)
    (hk : w.mm = s.mm ∧ w.mmx = s.mmx ∧ w.mxcsr = s.mxcsr ∧ w.mcdt = s.mcdt) : Ends rb s u :=
  ⟨ht.rd.trans hrd, ht.wr.trans hwr, fun r hr => by
      obtain ⟨h0, h1, h2⟩ := saved_ne hr
      rw [ht.gpr r h0 h1 h2]; exact hs r hr,
    ht.ecx, ht.cf, ht.zf, ht.sf, ht.of, ht.xmm, ht.hi, ht.mm.trans hk.1, ht.mmx.trans hk.2.1,
    ht.mxcsr.trans hk.2.2.1, ht.mcdt.trans hk.2.2.2⟩

/-- Two scrubbed runs from states that agree outside the buffers, which
agree on the memory outside the buffers on return, agree outside the
buffers but the result's `rb` bits. -/
theorem Ends.outside {rb : Nat} {s₁ s₂ u₁ u₂ : State} (ho : Outside 0 s₁ s₂) (k₁ : Ends rb s₁ u₁)
    (k₂ : Ends rb s₂ u₂) (hm : ∀ x, (∀ r ∈ s₁.rd ++ s₁.wr, ¬ r.Contains x 1) → u₁.mem x = u₂.mem x) :
    Outside rb u₁ u₂ ∧ FlagsDefined u₁ := by
  obtain ⟨ord, owr, oreg, -, -, -, -, -, -, omm, ommx, omxcsr, omcdt, -⟩ := ho
  refine ⟨⟨k₁.rd.trans (ord.trans k₂.rd.symm), k₁.wr.trans (owr.trans k₂.wr.symm), fun r h0 h2 => ?_,
    k₁.hi.trans k₂.hi.symm, k₁.cf.trans k₂.cf.symm, k₁.zf.trans k₂.zf.symm, k₁.sf.trans k₂.sf.symm,
    k₁.of.trans k₂.of.symm, funext fun x => (k₁.xmm x).trans (k₂.xmm x).symm,
    k₁.mm.trans (omm.trans k₂.mm.symm), k₁.mmx.trans (ommx.trans k₂.mmx.symm),
    k₁.mxcsr.trans (omxcsr.trans k₂.mxcsr.symm), k₁.mcdt.trans (omcdt.trans k₂.mcdt.symm),
    fun x hx => hm x (by rw [← k₁.rd, ← k₁.wr]; exact hx)⟩, ?_⟩
  · rcases saved_or_ecx r h0 h2 with rfl | hr
    · exact k₁.ecx.trans k₂.ecx.symm
    · rw [k₁.saved r hr, k₂.saved r hr]
      exact oreg r h0 h2
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [k₁.cf, k₁.zf, k₁.sf, k₁.of]

/-- What `Verified.scrub` and `Verified.scrubAll` need of the calling convention
a contract is for: `abi`'s, possibly with tables of constants
(`Abi.withConsts`), which add readable regions apart from the stack the
function uses, and with tables of functions (`Abi.withTables`). -/
structure ScrubAbi (A : Abi isa) : Prop where
  ptrBits : A.ptrBits = 32
  mem : ∀ s, A.mem s = s.mem
  ret : ∀ s, A.ret s = s.gpr .edx ++ s.gpr .eax
  reserved : A.reserved = abi.reserved
  wr : ∀ s, A.wr s = s.wr
  wf : ∀ ws n s, A.wf ws n s → (n = 0 ∨ n ≤ (s.gpr .esp).toNat) ∧
    ∀ r ∈ s.rd, r ∉ A.rd s → ∀ q ∈ abi.reserved n s, q.Disjoint r
  pub : ∀ s₁ s₂, A.pub s₁ s₂ → s₁.gpr .esp = s₂.gpr .esp
  rdSub : ∀ s r, r ∈ A.rd s → r ∈ s.rd
  argsLen : ∀ ws f, A.args ws = some f → ∀ s, (f s).length = ws.length

theorem abi_args_len (ws : List Nat) (f : State → List (BitVec 64)) (h : abi.args ws = some f) (s : State) :
    (f s).length = ws.length := by
  simp only [abi] at h
  split at h <;> cases h
  simp only [List.length_map, List.length_zip, argSlots_length, Nat.min_self]

theorem abi_wf_stack {ws : List Nat} {n : Nat} {s : State} (h : abi.wf ws n s) :
    n = 0 ∨ n ≤ (s.gpr .esp).toNat := by
  cases n with
  | zero => exact .inl rfl
  | succ n => exact .inr h.1

theorem ScrubAbi.plain : ScrubAbi abi :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl,
    fun _ _ _ h => ⟨abi_wf_stack h, fun _ hr hn => absurd hr hn⟩, fun _ _ h => h, fun _ _ h => h, abi_args_len⟩

theorem ScrubAbi.consts (cs : List (String × List (BitVec 64))) : ScrubAbi (abi.withConsts cs) := by
  cases cs with
  | nil => exact ScrubAbi.plain
  | cons c cs =>
    refine ⟨rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl, fun ws n s h => ?_, fun _ _ h => h.1,
      fun _ _ h => List.mem_of_mem_take h, abi_args_len⟩
    obtain ⟨hw, hdrop, -, hdis, -⟩ := h
    refine ⟨abi_wf_stack hw, fun r hr hn q hq => ?_⟩
    have hr' : r ∈ (abi.rd s).drop ((abi.rd s).length - (c :: cs).length) := by
      change r ∈ abi.rd s at hr
      rw [← List.take_append_drop ((abi.rd s).length - (c :: cs).length) (abi.rd s)] at hr
      rcases List.mem_append.mp hr with h | h
      · exact absurd h hn
      · exact h
    rw [hdrop] at hr'
    exact ((hdis r hr').2.2 q hq).symm

theorem ScrubAbi.tables {A : Abi isa} (hA : ScrubAbi A) (sig : Sig) (ts : List (String × List FnTable)) :
    ScrubAbi (A.withTables sig ts) := by
  cases ts with
  | nil => exact hA
  | cons t ts =>
    exact ⟨hA.ptrBits, hA.mem, hA.ret, hA.reserved, hA.wr, fun ws n s h => hA.wf ws n s h.1,
      fun s₁ s₂ h => hA.pub s₁ s₂ h.1, hA.rdSub, hA.argsLen⟩

/-- The calling convention of every x86 artifact (`Api.artifact`). -/
theorem ScrubAbi.of (cs : List (String × List (BitVec 64))) (sig : Sig) (ts : List (String × List FnTable)) :
    ScrubAbi ((abi.withConsts cs).withTables sig ts) :=
  (ScrubAbi.consts cs).tables sig ts

/-- A postcondition of `Sig.contract` reads of the state on return its
memory and the bits of its result. -/
theorem contract_post_scrub {A : Abi isa} (hA : ScrubAbi A) {sig : Sig}
    {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {s u u' : State}
    (h : (sig.contract A pre post wa stack leak).post s u) (hm : u'.mem = u.mem)
    (hr : (u'.gpr .edx ++ u'.gpr .eax).setWidth (sig.retBits A.ptrBits) =
      (u.gpr .edx ++ u.gpr .eax).setWidth (sig.retBits A.ptrBits)) :
    (sig.contract A pre post wa stack leak).post s u' := by
  simp only [Sig.contract] at h ⊢
  split at h
  · exact h.elim
  · rename_i vals hv
    simp only [hA.mem, hA.ret] at h ⊢
    rw [hm, hr]
    exact h

/-- Two runs that agree on what is public have the same stack pointer. -/
theorem contract_pub_sp {A : Abi isa} (hA : ScrubAbi A) {sig : Sig}
    {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {s₁ s₂ : State}
    (h : (sig.contract A pre post wa stack leak).pub s₁ s₂) : s₁.gpr .esp = s₂.gpr .esp := by
  simp only [Sig.contract] at h
  split at h
  · exact h.elim
  · cases leak with
    | none => exact hA.pub _ _ h.1
    | some f => exact hA.pub _ _ h.1.1

/-- What `Sig.contract` takes as public includes what its calling convention does. -/
theorem contract_pub {A : Abi isa} {sig : Sig}
    {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {s₁ s₂ : State}
    (h : (sig.contract A pre post wa stack leak).pub s₁ s₂) : A.pub s₁ s₂ := by
  simp only [Sig.contract] at h
  split at h
  · exact h.elim
  · cases leak with
    | none => exact h.1
    | some f => exact h.1.1

/-- The instructions of code with none an MMX instruction. -/
theorem noMmx_instrs {c : Prog isa} (h : c.allInstrs (fun i => !i.isMmx) = true) :
    ∀ i ∈ instrs c, i.isMmx = false := by
  rw [Code.allInstrs_eq, List.all_eq_true] at h
  intro i hi
  simpa using h i hi

/-- Running `scrub rb c` is running `c`, then `tail rb`. -/
theorem exec_scrub {rb : Nat} (hrb : rb = 0 ∨ rb = 32 ∨ rb = 64) {c : Prog isa} {s u' : State}
    {t : List Leak} (h : Exec isa (scrub rb c) s t u') :
    ∃ u, Exec isa c s t u ∧ execBlock isa (tail rb) u = some (u', []) := by
  cases h with
  | seq a b =>
    cases b with
    | block hb =>
      rename_i u t₁ t₂
      obtain ⟨w, hw, -⟩ := tail_run hrb u
      rw [hw, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨u, by simpa using a, hw⟩

/-- `scrub rb c` meets the contract of `c`, code that calls nothing, has no
frame and no MMX instruction, and returns without secret residue. -/
theorem Verified.scrub {A : Abi isa} (hA : ScrubAbi A) {sig : Sig}
    {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {c : Prog isa}
    (hv : Verified target c (sig.contract A pre post wa stack leak)) (hn : c.noCalls = true)
    (hm : c.allInstrs (fun i => !i.isMmx) = true)
    {rb : Nat} (e : rb = sig.retBits A.ptrBits) :
    Verified target (Impl.Scrub.X86.scrub rb c) (sig.contract A pre post wa stack leak) ∧
      NoResidue (Impl.Scrub.X86.scrub rb c) (sig.contract A pre post wa stack leak) rb := by
  have hrb : rb = 0 ∨ rb = 32 ∨ rb = 64 := by rw [e, hA.ptrBits]; exact retBits_cases sig
  refine ⟨⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ u₁ u₂ p₁ p₂ hp e₁ e₂ => ?_, hv.2.2⟩, ?_⟩
  · obtain ⟨t, u, he, habi, hpost⟩ := hv.1 s hs
    obtain ⟨u', hb, ok⟩ := tail_run hrb u
    refine ⟨t ++ [], u', .seq he (.block hb), ⟨fun r hr => ?_, by rw [ok.mem]; exact habi.2⟩,
      contract_post_scrub hA hpost ok.mem (e ▸ ok.lo)⟩
    obtain ⟨h0, h1, h2⟩ := saved_ne hr
    rw [ok.gpr r h0 h1 h2]; exact habi.1 r hr
  · obtain ⟨w₁, a₁, -⟩ := exec_scrub hrb e₁
    obtain ⟨w₂, a₂, -⟩ := exec_scrub hrb e₂
    exact hv.2.1 s₁ s₂ t₁ t₂ w₁ w₂ p₁ p₂ hp a₁ a₂
  · intro s₁ s₂ t₁ t₂ u₁ u₂ p₁ p₂ _ ho _ e₁ e₂
    -- Each run keeps what the calling convention preserves, and the memory outside its buffers.
    have keep : ∀ {s u : State} {t : List Leak}, (sig.contract A pre post wa stack leak).pre s →
        Exec isa (Impl.Scrub.X86.scrub rb c) s t u → Ends rb s u ∧ Frame s.wr s.mem u.mem := by
      intro s u t hs h
      obtain ⟨w, a, b⟩ := exec_scrub hrb h
      obtain ⟨t', w', a', habi, -⟩ := hv.1 s hs
      obtain ⟨-, rfl⟩ := Exec.det a a'
      obtain ⟨hrd, hwr, hf⟩ := Exec.regions a hn
      obtain ⟨u', hb, ok⟩ := tail_run hrb w
      rw [hb, Option.some.injEq, Prod.mk.injEq] at b
      obtain ⟨rfl, -⟩ := b
      exact ⟨Ends.of_tail ok hrd hwr habi.1 (Exec.keep a (noMmx_instrs hm)), ok.mem ▸ hf⟩
    obtain ⟨k₁, f₁⟩ := keep p₁ e₁
    obtain ⟨k₂, f₂⟩ := keep p₂ e₂
    refine Ends.outside ho k₁ k₂ fun x hx => ?_
    rw [f₁ x fun r hr => hx r (List.mem_append_right _ hr),
      f₂ x fun r hr => hx r (List.mem_append_right _ (ho.2.1 ▸ hr))]
    exact ho.2.2.2.2.2.2.2.2.2.2.2.2.2 x hx

/-! ## Code with frames

Code with calls and frames also writes the stack below `esp`: at most
`stackUse c` bytes of it (`Exec.frameSp`), which hold what its frames held
and the return addresses of its calls. `scrubAll rb n c` is `c`, then a frame
of the `n` bytes below `esp` zeroed (`wipeBelow`), then `tail rb`. The
model's frames are of less than a page, so the wipe is in nested frames of
the sizes `chunks n`, each of at most 4080 bytes, zeroed by 16 bytes at a
time and then by doublewords, or, in a frame of at least 1024 bytes, its top
bytes so and the rest by a loop of 64 bytes an iteration (`zeroFrameP`,
`loop_run`), which changes only `ecx` and the flags besides (`wipe`): when
the frames are released, every
byte of the `n` is what the releases leave of zero, and every other byte
outside the buffers is what it was. The frames are apart from the buffers
and from the return address (the contract reserves them), so a
postcondition that reads the memory on return only within the buffers
(`PostOut`) still holds, and so does the calling convention.

The size of the stack wiped is any multiple of 4 bytes (`FrameOk`).

What the releases leave in those bytes is the model's (`lose`), which a
proof may not read back, but it depends only on `esp` and the state's
unknowns (`wipeMem`, `wipeZ`). Two runs of `c` whose traces agree, as
constant time makes them, and that call indirectly only functions whose
addresses they agree on, end with the same unknowns (`Exec.path`), so two
runs of `scrubAll rb n c` agree on those bytes on return. The functions of the
registration's tables of functions are such (`tablesCall`, whose addresses
the contract makes public, `tables_pub_fnAddr`): `Verified.scrubAllT`
covers code that calls through them, and code with no indirect call
(`noIcall`). What the functions called indirectly use of the stack is in
`stackUse c`, as what those called directly use is. -/

/-- A size of stack `scrubAll` wipes: a positive multiple of 4 bytes. -/
abbrev FrameOk (n : Nat) : Prop := 0 < n ∧ n % 4 = 0

/-- What `Sig.contract` gives of the stack it reserves: there is that much,
apart from every region the code may read or write. -/
theorem contract_pre_scrub {A : Abi isa} (hA : ScrubAbi A) {sig : Sig}
    {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {s : State}
    (h : (sig.contract A pre post wa stack leak).pre s) (hn : stack ≠ 0) :
    stack ≤ (s.gpr .esp).toNat ∧ ∀ r ∈ s.rd ++ s.wr, (below (s.gpr .esp) stack).Disjoint r := by
  simp only [Sig.contract] at h
  split at h
  · exact h.elim
  rename_i vals _
  obtain ⟨hwf, hrd, hwr, -, hres, -⟩ := h
  obtain ⟨hst, hcon⟩ := hA.wf _ _ _ hwf
  have hsp : stack ≤ (s.gpr .esp).toNat := hst.resolve_left hn
  have hres' : ∀ r ∈ abi.reserved stack s, ∀ a ∈ (Sig.bufs sig.params (vals s) ++
      (Sig.lists A.ptrBits (A.mem s) sig.params (vals s)).map fun r => (r, false)) ++
      (A.argArea ((sig.words A.ptrBits).map (·.bits A.ptrBits)) s).map
        (fun (r, w) => (r, w && wa)), r.Disjoint a.1 := by
    rw [← hA.reserved]; exact hres
  have hb : below (s.gpr .esp) stack ∈ abi.reserved stack s := by
    cases stack with
    | zero => exact absurd rfl hn
    | succ n => simp [abi, stackBelow, below, Taint.sub_setWidth hsp]
  refine ⟨hsp, fun r hr => ?_⟩
  rcases List.mem_append.mp hr with hr | hr
  · by_cases hn' : r ∈ A.rd s
    · rw [hrd] at hn'
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hn'
      exact hres' _ hb a (List.mem_filter.mp ha).1
    · exact hcon r hr hn' _ hb
  · rw [← hA.wr, hwr] at hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    exact hres' _ hb a (List.mem_filter.mp ha).1

/-- A postcondition that reads the memory on return only within the
buffers, and of the result only its `rb` bits (`Verified.scrubAll`'s `hpost`). -/
def PostOut (k : Contract isa) (rb : Nat) : Prop :=
  ∀ s u u', k.pre s → k.post s u →
    (∀ x, (∃ r ∈ s.rd ++ s.wr, r.Contains x 1) → u'.mem x = u.mem x) →
    (u'.gpr .edx ++ u'.gpr .eax).setWidth rb = (u.gpr .edx ++ u.gpr .eax).setWidth rb → k.post s u'

/-- `PostOut` of a contract `Sig.contract` derives, from its postcondition's
reading the memory on return only within the buffers. -/
theorem postOut_of_local {A : Abi isa} (hA : ScrubAbi A) {sig : Sig}
    {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}
    (hl : ∀ vs m m₁ m₂ r, vs.length = (sig.words A.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words A.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words A.ptrBits) post vs m m₂ r) :
    PostOut (sig.contract A pre post wa stack leak) (sig.retBits A.ptrBits) := by
  intro s u u' hs hp hm hr
  simp only [Sig.contract] at hs hp ⊢
  revert hs hp
  cases hargs : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) with
  | none => intro hs; exact hs.elim
  | some vals =>
    intro hs hp
    simp only at hs hp ⊢
    obtain ⟨-, hrd, hwr, -⟩ := hs
    rw [hA.ret, hA.mem, hA.mem] at hp ⊢
    rw [hr]
    refine hl (vals s) _ _ _ _ (by rw [hA.argsLen _ _ hargs s, List.length_map]) (fun b hb a ha => ?_) hp
    have hin : b.1 ∈ s.rd ++ s.wr := by
      cases hw : b.2
      · apply List.mem_append_left; apply hA.rdSub; rw [hrd]
        exact List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_left _ hb),
          by simp [hw]⟩, rfl⟩
      · apply List.mem_append_right; rw [← hA.wr, hwr]
        exact List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_left _ hb),
          hw⟩, rfl⟩
    exact (hm a ⟨b.1, hin, ha⟩).symm

/-- The return address, at `esp`, is apart from the stack below it. -/
theorem ret_slot_disjoint {e : BitVec 32} {n : Nat} (hn : n ≤ e.toNat) :
    ∀ r' ∈ [below e n], Region.Disjoint ⟨e.setWidth 64, 4⟩ r' := by
  intro r' hr' x h₁ h₂
  rw [List.mem_singleton.mp hr'] at h₂
  simp only [below, Taint.sub_setWidth hn] at h₂
  refine Offset.disjoint_below_above (e.setWidth 64) (m := n) (a := 0) (l := 4) (by omega_using [hn]) x h₂ ?_
  simpa using h₁

/-! ### The wipe's run -/

/-- `m` with the bytes at offsets `lo` to `hi - 1` from `q` zeroed. -/
def zeroOn (q : Addr) (lo hi : Nat) (m : Mem) : Mem :=
  fun x => if lo ≤ (x - q).toNat ∧ (x - q).toNat < hi then 0 else m x

theorem zeroOn_self (q : Addr) (a : Nat) (m : Mem) : zeroOn q a a m = m := by
  funext x; simp only [zeroOn]; split
  · next h => omega_using [h.1, h.2]
  · rfl

theorem zeroOn_zeroOn (q : Addr) {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) (m : Mem) :
    zeroOn q b c (zeroOn q a b m) = zeroOn q a c m := by
  funext x; simp only [zeroOn]
  generalize (x - q).toNat = d
  repeat' split
  all_goals first | (exfalso; omega) | rfl

/-- A store of `w / 8` zero bytes at offset `lo` from `q`, then the bytes
from `lo + w / 8` zeroed, is the bytes from `lo` zeroed. -/
theorem zeroOn_writeW (q : Addr) {lo hi w : Nat} (hl : lo + w / 8 ≤ hi) (hh : hi ≤ 2 ^ 64) (m : Mem) :
    zeroOn q (lo + w / 8) hi (m.writeW (q + BitVec.ofNat 64 lo) (0 : BitVec w)) = zeroOn q lo hi m := by
  funext x
  have e := Offset.lt_iff x q (d := lo) (n := w / 8) (by omega_using [hl, hh])
  simp only [zeroOn, Mem.writeW, Mem.write]
  generalize (x - (q + BitVec.ofNat 64 lo)).toNat = r at e ⊢
  generalize (x - q).toNat = d at e ⊢
  repeat' split
  all_goals first | (exfalso; omega) | rfl | simp

/-- The trace of `stores16 k n` from `esp = q`. -/
def tr16 (q : BitVec 32) : Nat → Nat → List Leak
  | _, 0 => []
  | k, n + 1 => .addr ((q + BitVec.ofNat 32 (16 * k)).setWidth 64) :: tr16 q (k + 1) n

/-- The trace of `stores4 k n` from `esp = q`. -/
def tr4 (q : BitVec 32) : Nat → Nat → List Leak
  | _, 0 => []
  | k, n + 1 => .addr ((q + BitVec.ofNat 32 (4 * k)).setWidth 64) :: tr4 q (k + 1) n

/-- `stores16 k n` zeroes the bytes at offsets `16k` to `16(k + n) - 1`
from `esp = q`, in a writable frame of `b` bytes at `q`, with `xmm0` zero. -/
theorem stores16_run (q : BitVec 32) (b : Nat) (hq : q.toNat + b ≤ 2 ^ 32) :
    ∀ (n k : Nat) (u : State), 16 * (k + n) ≤ b → u.xmm .xmm0 = 0 → u.gpr .esp = q →
      (⟨q.setWidth 64, b⟩ : Region) ∈ u.wr →
      execBlock isa (stores16 k n) u =
        some ({ u with mem := zeroOn (q.setWidth 64) (16 * k) (16 * (k + n)) u.mem }, tr16 q k n)
  | 0, k, u, _, _, _, _ => by
    simp only [stores16, execBlock, tr16, Nat.add_zero, zeroOn_self]
  | n + 1, k, u, hk, h0, h1, hw => by
    have hlt : q.toNat + 16 * k < 2 ^ 32 := by omega_using [hk, hq]
    have ha : (q + BitVec.ofNat 32 (16 * k)).setWidth 64 = q.setWidth 64 + BitVec.ofNat 64 (16 * k) :=
      addr_eq hlt
    have hin : InRegions u.wr ((q + BitVec.ofNat 32 (16 * k)).setWidth 64) 16 :=
      ⟨_, hw, by rw [ha]; exact Offset.contains_base _ (by omega_using [hk]) (by omega_using [hlt])⟩
    have hx : exec (.movdquStore ⟨.esp, 16 * k⟩ .xmm0 : Instr) u =
        some { u with mem := u.mem.writeW ((q + BitVec.ofNat 32 (16 * k)).setWidth 64) (u.xmm .xmm0) } := by
      simp only [reduceExec, State.store128, State.ea, h1, hin, ↓reduceIte]
    have hst := stores16_run q b hq n (k + 1)
      { u with mem := u.mem.writeW ((q + BitVec.ofNat 32 (16 * k)).setWidth 64) (u.xmm .xmm0) }
      (by omega_using [hk]) h0 h1 hw
    have hA : (isa.addrs (.movdquStore ⟨.esp, 16 * k⟩ .xmm0 : Instr) u).map Leak.addr =
        [.addr ((q + BitVec.ofNat 32 (16 * k)).setWidth 64)] := by
      simp only [addrs, State.ea, h1, List.map_cons, List.map_nil]
    simp only [stores16, execBlock, hx, hst, Option.map_some, hA, List.cons_append, List.nil_append, tr16]
    rw [ha, h0, show 16 * (k + 1) = 16 * k + 128 / 8 by omega_using [],
      zeroOn_writeW _ (by omega_using [hk]) (by omega_using [hk, hq]),
      show k + 1 + n = k + (n + 1) by omega_using []]

/-- `stores4 k n` zeroes the bytes at offsets `4k` to `4(k + n) - 1` from
`esp = q`, in a writable frame of `b` bytes at `q`, with `ecx` zero if it
stores anything. -/
theorem stores4_run (q : BitVec 32) (b : Nat) (hq : q.toNat + b ≤ 2 ^ 32) :
    ∀ (n k : Nat) (u : State), 4 * (k + n) ≤ b → (0 < n → u.gpr .ecx = 0) → u.gpr .esp = q →
      (⟨q.setWidth 64, b⟩ : Region) ∈ u.wr →
      execBlock isa (stores4 k n) u =
        some ({ u with mem := zeroOn (q.setWidth 64) (4 * k) (4 * (k + n)) u.mem }, tr4 q k n)
  | 0, k, u, _, _, _, _ => by
    simp only [stores4, execBlock, tr4, Nat.add_zero, zeroOn_self]
  | n + 1, k, u, hk, h0, h1, hw => by
    have h0' := h0 (by omega_using [])
    have hlt : q.toNat + 4 * k < 2 ^ 32 := by omega_using [hk, hq]
    have ha : (q + BitVec.ofNat 32 (4 * k)).setWidth 64 = q.setWidth 64 + BitVec.ofNat 64 (4 * k) :=
      addr_eq hlt
    have hin : InRegions u.wr ((q + BitVec.ofNat 32 (4 * k)).setWidth 64) 4 :=
      ⟨_, hw, by rw [ha]; exact Offset.contains_base _ (by omega_using [hk]) (by omega_using [hlt])⟩
    have hx : exec (.store ⟨.esp, 4 * k⟩ .ecx : Instr) u =
        some { u with mem := u.mem.writeW ((q + BitVec.ofNat 32 (4 * k)).setWidth 64) (u.gpr .ecx) } := by
      simp only [reduceExec, State.store32, State.ea, h1, hin, ↓reduceIte]
    have hst := stores4_run q b hq n (k + 1)
      { u with mem := u.mem.writeW ((q + BitVec.ofNat 32 (4 * k)).setWidth 64) (u.gpr .ecx) }
      (by omega_using [hk]) (fun _ => h0') h1 hw
    have hA : (isa.addrs (.store ⟨.esp, 4 * k⟩ .ecx : Instr) u).map Leak.addr =
        [.addr ((q + BitVec.ofNat 32 (4 * k)).setWidth 64)] := by
      simp only [addrs, State.ea, h1, List.map_cons, List.map_nil]
    simp only [stores4, execBlock, hx, hst, Option.map_some, hA, List.cons_append, List.nil_append, tr4]
    rw [ha, h0', show 4 * (k + 1) = 4 * k + 32 / 8 by omega_using [],
      zeroOn_writeW _ (by omega_using [hk]) (by omega_using [hk, hq]),
      show k + 1 + n = k + (n + 1) by omega_using []]

/-- The trace of `zeroFrame b` from `esp = q`. -/
def frameTr (q : BitVec 32) (b : Nat) : List Leak := tr16 q 0 (b / 16) ++ tr4 q (4 * (b / 16)) (b % 16 / 4)

/-- `zeroFrame b` zeroes the frame of `b` bytes at `esp = q`. -/
theorem zeroFrame_run (q : BitVec 32) (b : Nat) (hq : q.toNat + b ≤ 2 ^ 32) (hb : b % 4 = 0) (u : State)
    (h0 : u.xmm .xmm0 = 0) (h2 : b % 16 ≠ 0 → u.gpr .ecx = 0) (h1 : u.gpr .esp = q)
    (hw : (⟨q.setWidth 64, b⟩ : Region) ∈ u.wr) :
    execBlock isa (zeroFrame b) u = some ({ u with mem := zeroOn (q.setWidth 64) 0 b u.mem }, frameTr q b) := by
  have hm : zeroOn (q.setWidth 64) (4 * (4 * (b / 16))) (4 * (4 * (b / 16) + b % 16 / 4))
      (zeroOn (q.setWidth 64) (16 * 0) (16 * (0 + b / 16)) u.mem) = zeroOn (q.setWidth 64) 0 b u.mem := by
    rw [show 16 * 0 = 0 from rfl, show 4 * (4 * (b / 16)) = 16 * (0 + b / 16) by omega_using [],
      zeroOn_zeroOn _ (by omega_using []) (by omega_using [hb]),
      show 4 * (4 * (b / 16) + b % 16 / 4) = b by omega_using [hb]]
  rw [zeroFrame, execBlock_append,
    stores16_run q b hq (b / 16) 0 u (by omega_using []) h0 h1 hw, Option.bind_some,
    stores4_run q b hq (b % 16 / 4) (4 * (b / 16))
      ({ u with mem := zeroOn (q.setWidth 64) (16 * 0) (16 * (0 + b / 16)) u.mem } : State) (by omega_using [hb])
      (fun h => h2 (by omega_using [h])) h1 hw]
  simp only [Option.map_some, hm, frameTr]

/-- What a frame's zeroing keeps: everything but `ecx`, the flags and the
memory. -/
structure WKeep (u u' : State) : Prop where
  gpr : ∀ r, r ≠ .ecx → u'.gpr r = u.gpr r
  xmm : u'.xmm = u.xmm
  rd : u'.rd = u.rd
  wr : u'.wr = u.wr
  uk : u'.unknowns = u.unknowns
  mm : u'.mm = u.mm
  mmx : u'.mmx = u.mmx
  mxcsr : u'.mxcsr = u.mxcsr
  mcdt : u'.mcdt = u.mcdt

theorem WKeep.refl (u : State) : WKeep u u := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem WKeep.trans {u v w : State} (a : WKeep u v) (b : WKeep v w) : WKeep u w :=
  ⟨fun r h => (b.gpr r h).trans (a.gpr r h), b.xmm.trans a.xmm, b.rd.trans a.rd, b.wr.trans a.wr,
    b.uk.trans a.uk, b.mm.trans a.mm, b.mmx.trans a.mmx, b.mxcsr.trans a.mxcsr, b.mcdt.trans a.mcdt⟩

/-- A state with only its memory changed keeps what `WKeep` asks. -/
theorem WKeep.mem (u : State) (m : Mem) : WKeep u { u with mem := m } :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `movdqu [r + d], xmm0`, from a state where `r` holds `p`. -/
theorem movdquStore_run {r : Reg} {d : Nat} {u : State} {p : BitVec 32} (hp : u.gpr r = p)
    (hin : InRegions u.wr ((p + BitVec.ofNat 32 d).setWidth 64) 16) :
    exec (.movdquStore ⟨r, d⟩ .xmm0 : Instr) u =
      some { u with mem := u.mem.writeW ((p + BitVec.ofNat 32 d).setWidth 64) (u.xmm .xmm0) } := by
  simp only [reduceExec, State.store128, State.ea, hp, hin, ↓reduceIte]

/-- `movdquStore_run`, from a state of the memory `m` and the rest of `s`. -/
theorem movdquStore_run' {r : Reg} {d : Nat} {s : State} {m : Mem} {p : BitVec 32} (hp : s.gpr r = p)
    (hin : InRegions s.wr ((p + BitVec.ofNat 32 d).setWidth 64) 16) :
    exec (.movdquStore ⟨r, d⟩ .xmm0 : Instr) { s with mem := m } =
      some { s with mem := m.writeW ((p + BitVec.ofNat 32 d).setWidth 64) (s.xmm .xmm0) } := by
  simp only [reduceExec, State.store128, State.ea, hp, hin, ↓reduceIte]

/-- Four stores of 16 zero bytes at offsets `lo`, `lo + 16`, `lo + 32` and
`lo + 48` from `Q` zero the 64 bytes from offset `lo`. -/
theorem zeroOn_write4 (Q : Addr) (lo : Nat) (h : lo + 64 ≤ 2 ^ 64) (m : Mem) :
    (((m.writeW (Q + BitVec.ofNat 64 (lo + 0)) (0 : BitVec 128)).writeW (Q + BitVec.ofNat 64 (lo + 16))
      (0 : BitVec 128)).writeW (Q + BitVec.ofNat 64 (lo + 32)) (0 : BitVec 128)).writeW
      (Q + BitVec.ofNat 64 (lo + 48)) (0 : BitVec 128) = zeroOn Q lo (lo + 64) m := by
  have e3 := zeroOn_writeW Q (lo := lo + 48) (hi := lo + 64) (w := 128) (by omega_using []) h
    (((m.writeW (Q + BitVec.ofNat 64 (lo + 0)) (0 : BitVec 128)).writeW (Q + BitVec.ofNat 64 (lo + 16))
      (0 : BitVec 128)).writeW (Q + BitVec.ofNat 64 (lo + 32)) (0 : BitVec 128))
  have e2 := zeroOn_writeW Q (lo := lo + 32) (hi := lo + 64) (w := 128) (by omega_using []) h
    ((m.writeW (Q + BitVec.ofNat 64 (lo + 0)) (0 : BitVec 128)).writeW (Q + BitVec.ofNat 64 (lo + 16))
      (0 : BitVec 128))
  have e1 := zeroOn_writeW Q (lo := lo + 16) (hi := lo + 64) (w := 128) (by omega_using []) h
    (m.writeW (Q + BitVec.ofNat 64 (lo + 0)) (0 : BitVec 128))
  have e0 := zeroOn_writeW Q (lo := lo + 0) (hi := lo + 64) (w := 128) (by omega_using []) h m
  rw [show lo + 48 + 128 / 8 = lo + 64 by omega_using []] at e3
  rw [show lo + 32 + 128 / 8 = lo + 48 by omega_using []] at e2
  rw [show lo + 16 + 128 / 8 = lo + 32 by omega_using []] at e1
  rw [show lo + 0 + 128 / 8 = lo + 16 by omega_using []] at e0
  calc _ = zeroOn Q (lo + 64) (lo + 64) _ := (zeroOn_self _ _ _).symm
    _ = _ := by rw [e3, e2, e1, e0, Nat.add_zero]

/-- The trace of an iteration of `zeroLoop` that zeroes the 64 bytes at
offset `64 j` from `esp = q`. -/
def bodyTr (q : BitVec 32) (j : Nat) : List Leak :=
  [.addr ((q + BitVec.ofNat 32 (64 * j) + BitVec.ofNat 32 0).setWidth 64),
   .addr ((q + BitVec.ofNat 32 (64 * j) + BitVec.ofNat 32 16).setWidth 64),
   .addr ((q + BitVec.ofNat 32 (64 * j) + BitVec.ofNat 32 32).setWidth 64),
   .addr ((q + BitVec.ofNat 32 (64 * j) + BitVec.ofNat 32 48).setWidth 64)]

/-- The 16 bytes at offset `64 j + d` from `q`, within the frame of `b`
bytes at `q`, are writable. -/
theorem in16 {q : BitVec 32} {b j d : Nat} (hq : q.toNat + b ≤ 2 ^ 32) (hj : 64 * j + d + 16 ≤ b)
    {wr : List Region} (hw : (⟨q.setWidth 64, b⟩ : Region) ∈ wr) :
    InRegions wr ((q + BitVec.ofNat 32 (64 * j) + BitVec.ofNat 32 d).setWidth 64) 16 := by
  have hlt : q.toNat + (64 * j + d) < 2 ^ 32 := by omega_using [hq, hj]
  have ha : (q + BitVec.ofNat 32 (64 * j) + BitVec.ofNat 32 d).setWidth 64 =
      q.setWidth 64 + BitVec.ofNat 64 (64 * j + d) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact addr_eq hlt
  exact ⟨_, hw, by rw [ha]; exact Offset.contains_base _ (by omega_using [hj]) (by omega_using [hlt])⟩

/-- The address at offset `64 j + d` from `q`, in 64 bits. -/
theorem addr16 {q : BitVec 32} {b j d : Nat} (hq : q.toNat + b ≤ 2 ^ 32) (hj : 64 * j + d + 16 ≤ b) :
    (q + BitVec.ofNat 32 (64 * j) + BitVec.ofNat 32 d).setWidth 64 =
      q.setWidth 64 + BitVec.ofNat 64 (64 * j + d) := by
  have hlt : q.toNat + (64 * j + d) < 2 ^ 32 := by omega_using [hq, hj]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact addr_eq hlt

/-- An iteration of `zeroLoop` from `ecx = q + 64 (j + 1)`: the 64 bytes at
offset `64 j` from `esp = q` zeroed, `ecx` at `q + 64 j`, and ZF set if
`j = 0`. -/
theorem body_run (q : BitVec 32) (b j : Nat) (hq : q.toNat + b ≤ 2 ^ 32) (hj : 64 * (j + 1) ≤ b)
    (u : State) (h0 : u.xmm .xmm0 = 0) (h1 : u.gpr .esp = q)
    (hc : u.gpr .ecx = q + BitVec.ofNat 32 (64 * (j + 1)))
    (hw : (⟨q.setWidth 64, b⟩ : Region) ∈ u.wr) :
    ∃ u', execBlock isa loopBody u = some (u', bodyTr q j) ∧
      u'.mem = zeroOn (q.setWidth 64) (64 * j) (64 * (j + 1)) u.mem ∧
      u'.gpr .ecx = q + BitVec.ofNat 32 (64 * j) ∧ u'.zf = some (j == 0) ∧ WKeep u u' := by
  have eP : u.gpr .ecx - (64 : BitVec 32) = q + BitVec.ofNat 32 (64 * j) := by
    rw [hc, show 64 * (j + 1) = 64 * j + 64 by omega_using [], BitVec.ofNat_add, ← BitVec.add_assoc]
    exact BitVec.add_sub_cancel _ _
  generalize hp : q + BitVec.ofNat 32 (64 * j) = p at eP
  -- `sub ecx, 64`
  have e₁ : exec (.alu .sub .ecx (.imm 64) : Instr) u = some
      ((arithFlags u (u.gpr .ecx - 64) (decide ((u.gpr .ecx).toNat < (64 : BitVec 32).toNat))
        (subOverflow (u.gpr .ecx) 64 (u.gpr .ecx - 64))).setReg .ecx (u.gpr .ecx - 64)) := by
    simp only [reduceExec, execAlu, readSrc, Option.bind_some]
  generalize hs₁ : ((arithFlags u (u.gpr .ecx - 64) (decide ((u.gpr .ecx).toNat < (64 : BitVec 32).toNat))
        (subOverflow (u.gpr .ecx) 64 (u.gpr .ecx - 64))).setReg .ecx (u.gpr .ecx - 64)) = s₁ at e₁
  have c₁ : s₁.gpr .ecx = p := by rw [← hs₁, RegUpd.gpr_setReg_self, eP]
  have k₁ : WKeep u s₁ := by
    subst hs₁
    exact ⟨fun r hr => by rw [RegUpd.gpr_setReg_of_ne _ _ hr]; rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have x₁ : s₁.xmm .xmm0 = 0 := by rw [k₁.xmm, h0]
  have w₁ : (⟨q.setWidth 64, b⟩ : Region) ∈ s₁.wr := by rw [k₁.wr]; exact hw
  have sp₁ : s₁.gpr .esp = q := by rw [k₁.gpr .esp (by decide), h1]
  rw [← hp] at c₁
  have hj' : 64 * j + 48 + 16 ≤ b := by omega_using [hj]
  -- the four stores
  generalize ha₀ : (q + BitVec.ofNat 32 (64 * j) + BitVec.ofNat 32 0).setWidth 64 = a₀
  generalize ha₁ : (q + BitVec.ofNat 32 (64 * j) + BitVec.ofNat 32 16).setWidth 64 = a₁
  generalize ha₂ : (q + BitVec.ofNat 32 (64 * j) + BitVec.ofNat 32 32).setWidth 64 = a₂
  generalize ha₃ : (q + BitVec.ofNat 32 (64 * j) + BitVec.ofNat 32 48).setWidth 64 = a₃
  have e₂ := movdquStore_run (d := 0) c₁ (in16 (d := 0) hq (by omega_using [hj']) w₁)
  rw [ha₀] at e₂
  have e₃ := movdquStore_run' (d := 16) (m := s₁.mem.writeW a₀ (s₁.xmm .xmm0)) c₁
    (in16 (d := 16) hq (by omega_using [hj']) w₁)
  rw [ha₁] at e₃
  have e₄ := movdquStore_run' (d := 32) (m := (s₁.mem.writeW a₀ (s₁.xmm .xmm0)).writeW a₁ (s₁.xmm .xmm0)) c₁
    (in16 (d := 32) hq (by omega_using [hj']) w₁)
  rw [ha₂] at e₄
  have e₅ := movdquStore_run' (d := 48)
    (m := ((s₁.mem.writeW a₀ (s₁.xmm .xmm0)).writeW a₁ (s₁.xmm .xmm0)).writeW a₂ (s₁.xmm .xmm0)) c₁
    (in16 (d := 48) hq (by omega_using [hj']) w₁)
  rw [ha₃] at e₅
  generalize hm : (((s₁.mem.writeW a₀ (s₁.xmm .xmm0)).writeW a₁ (s₁.xmm .xmm0)).writeW a₂
      (s₁.xmm .xmm0)).writeW a₃ (s₁.xmm .xmm0) = m₅ at e₅
  -- `cmp ecx, esp`
  have e₆ : exec (.alu .cmp .ecx (.reg .esp) : Instr) { s₁ with mem := m₅ } = some
      (arithFlags { s₁ with mem := m₅ } (s₁.gpr .ecx - s₁.gpr .esp)
        (decide ((s₁.gpr .ecx).toNat < (s₁.gpr .esp).toNat))
        (subOverflow (s₁.gpr .ecx) (s₁.gpr .esp) (s₁.gpr .ecx - s₁.gpr .esp))) := by
    simp only [reduceExec, execAlu, readSrc, Option.bind_some]
  refine ⟨arithFlags { s₁ with mem := m₅ } (s₁.gpr .ecx - s₁.gpr .esp)
        (decide ((s₁.gpr .ecx).toNat < (s₁.gpr .esp).toNat))
        (subOverflow (s₁.gpr .ecx) (s₁.gpr .esp) (s₁.gpr .ecx - s₁.gpr .esp)), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [loopBody, execBlock, e₁, e₂, e₃, e₄, e₅, e₆, Option.map_some, bodyTr, List.append_nil]
    simp [addrs, srcAddrs, State.ea, c₁]
  · show m₅ = _
    have mm₁ : s₁.mem = u.mem := by rw [← hs₁]; rfl
    rw [← hm, x₁, mm₁, ← ha₀, ← ha₁, ← ha₂, ← ha₃, addr16 (d := 0) hq (by omega_using [hj']),
      addr16 (d := 16) hq (by omega_using [hj']), addr16 (d := 32) hq (by omega_using [hj']),
      addr16 (d := 48) hq (by omega_using [hj']), zeroOn_write4 _ _ (by omega_using [hj', hq]),
      show 64 * j + 64 = 64 * (j + 1) by omega_using []]
  · show s₁.gpr .ecx = _
    rw [c₁, hp]
  · show some ((s₁.gpr .ecx - s₁.gpr .esp) == 0) = _
    rw [c₁, sp₁, BitVec.add_comm q, BitVec.add_sub_cancel]
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · rfl
    · have hne : BitVec.ofNat 32 (64 * j) ≠ 0 := fun h => by
        have e := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hj, hq])] at e
        simp at e; omega_using [e, hpos]
      rw [beq_false_of_ne hne, beq_false_of_ne (Nat.pos_iff_ne_zero.mp hpos)]
  · exact k₁.trans ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem zeroOn_zeroOn' (q : Addr) {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) (m : Mem) :
    zeroOn q a b (zeroOn q b c m) = zeroOn q a c m := by
  funext x; simp only [zeroOn]
  generalize (x - q).toNat = d
  repeat' split
  all_goals first | (exfalso; omega) | rfl

/-- The trace of `zeroLoop`'s loop from `ecx = q + 64 (j + 1)`. -/
def loopTr (q : BitVec 32) : Nat → List Leak
  | 0 => bodyTr q 0 ++ [.branch false]
  | j + 1 => bodyTr q (j + 1) ++ .branch true :: loopTr q j

/-- `zeroLoop`'s loop from `ecx = q + 64 (j + 1)` zeroes the `64 (j + 1)`
bytes at `esp = q`, and leaves `ecx` at `q`. -/
theorem loop_run (q : BitVec 32) (b : Nat) (hq : q.toNat + b ≤ 2 ^ 32) :
    ∀ (j : Nat) (u : State), 64 * (j + 1) ≤ b → u.xmm .xmm0 = 0 → u.gpr .esp = q →
      u.gpr .ecx = q + BitVec.ofNat 32 (64 * (j + 1)) → (⟨q.setWidth 64, b⟩ : Region) ∈ u.wr →
      ∃ u', Exec isa (.loop (.block loopBody) .ne) u (loopTr q j) u' ∧
        u'.mem = zeroOn (q.setWidth 64) 0 (64 * (j + 1)) u.mem ∧ WKeep u u'
  | 0, u, hj, h0, h1, hc, hw => by
    obtain ⟨u', e, hm, -, hz, hk⟩ := body_run q b 0 hq hj u h0 h1 hc hw
    refine ⟨u', .loopExit (.block e) ?_, by rw [hm], hk⟩
    show u'.zf.map (!·) = some false
    rw [hz]; rfl
  | j + 1, u, hj, h0, h1, hc, hw => by
    obtain ⟨u₁, e, hm, hc₁, hz, hk⟩ := body_run q b (j + 1) hq hj u h0 h1 hc hw
    obtain ⟨u', e', hm', hk'⟩ := loop_run q b hq j u₁ (by omega_using [hj]) (by rw [hk.xmm, h0])
      (by rw [hk.gpr .esp (by decide), h1]) hc₁ (by rw [hk.wr]; exact hw)
    refine ⟨u', .loopNext (.block e) ?_ e', ?_, hk.trans hk'⟩
    · show u₁.zf.map (!·) = some true
      rw [hz]; rfl
    · rw [hm', hm, zeroOn_zeroOn' _ (by omega_using []) (by omega_using [])]

/-- `zeroLoop (k + 1)` zeroes the `64 (k + 1)` bytes at `esp = q`, and
leaves `ecx` zero. -/
theorem zeroLoop_run (q : BitVec 32) (b k : Nat) (hq : q.toNat + b ≤ 2 ^ 32) (hk : 64 * (k + 1) ≤ b)
    (u : State) (h0 : u.xmm .xmm0 = 0) (h1 : u.gpr .esp = q)
    (hw : (⟨q.setWidth 64, b⟩ : Region) ∈ u.wr) :
    ∃ u', Exec isa (zeroLoop (k + 1)) u ([] ++ (loopTr q k ++ [])) u' ∧
      u'.mem = zeroOn (q.setWidth 64) 0 (64 * (k + 1)) u.mem ∧ u'.gpr .ecx = 0 ∧ WKeep u u' := by
  generalize hv : (BitVec.ofNat 32 (64 * (k + 1)) : BitVec 32) = v
  generalize hs : (arithFlags (u.setReg .ecx (u.gpr .esp)) (u.gpr .esp + v)
      (decide (2 ^ 32 ≤ (u.gpr .esp).toNat + v.toNat)) (addOverflow (u.gpr .esp) v (u.gpr .esp + v))).setReg
      .ecx (u.gpr .esp + v) = s
  have e₁ : execBlock isa [.mov .ecx (.reg .esp), .alu .add .ecx (.imm v)] u = some (s, []) := by
    rw [← hs]
    simp only [execBlock, isa, reduceExec, execAlu, readSrc, Option.map_some, Option.bind_some, addrs,
      srcAddrs, List.map_nil, List.nil_append, RegUpd.gpr_setReg_self]
  have ks : WKeep u s := by
    subst hs
    exact ⟨fun r hr => by rw [RegUpd.gpr_setReg_of_ne _ _ hr]; exact RegUpd.gpr_setReg_of_ne _ _ hr,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have cs : s.gpr .ecx = q + BitVec.ofNat 32 (64 * (k + 1)) := by
    rw [← hs, RegUpd.gpr_setReg_self, h1, hv]
  obtain ⟨u₁, e₂, hm, k₁⟩ := loop_run q b hq k s hk (by rw [ks.xmm, h0])
    (by rw [ks.gpr .esp (by decide), h1]) cs (by rw [ks.wr]; exact hw)
  have e₃ : execBlock isa [.mov .ecx (.imm 0)] u₁ = some (u₁.setReg .ecx 0, []) := by
    simp only [execBlock, isa, reduceExec, readSrc, Option.map_some, addrs, srcAddrs, List.map_nil,
      List.nil_append]
  refine ⟨_, ?_, ?_, RegUpd.gpr_setReg_self _ _ _, (ks.trans k₁).trans
    ⟨fun r hr => RegUpd.gpr_setReg_of_ne _ _ hr, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · rw [← hv] at e₁
    exact .seq (.block e₁) (.seq e₂ (.block e₃))
  · show u₁.mem = _
    rw [hm]; congr 1; rw [← hs]; rfl

/-- The trace of `zeroFrameP b` from `esp = q`. -/
def frameTrP (q : BitVec 32) (b : Nat) : List Leak :=
  if loopMin ≤ b / 16 then
    (tr16 q (4 * (b / 64)) (b % 64 / 16) ++ tr4 q (4 * (b / 16)) (b % 16 / 4)) ++
      ([] ++ (loopTr q (b / 64 - 1) ++ []))
  else frameTr q b

/-- `zeroFrameP b` zeroes the frame of `b` bytes at `esp = q`, and leaves
`ecx` zero or as it was. -/
theorem zeroFrameP_run (q : BitVec 32) (b : Nat) (hq : q.toNat + b ≤ 2 ^ 32) (hb : b % 4 = 0) (u : State)
    (h0 : u.xmm .xmm0 = 0) (h2 : b % 16 ≠ 0 → u.gpr .ecx = 0) (h1 : u.gpr .esp = q)
    (hw : (⟨q.setWidth 64, b⟩ : Region) ∈ u.wr) :
    ∃ u', Exec isa (zeroFrameP b) u (frameTrP q b) u' ∧ u'.mem = zeroOn (q.setWidth 64) 0 b u.mem ∧
      WKeep u u' ∧ (u'.gpr .ecx = 0 ∨ u'.gpr .ecx = u.gpr .ecx) := by
  unfold zeroFrameP frameTrP
  split
  · rename_i hl
    have hl' : 64 ≤ b / 16 := hl
    obtain ⟨k, hk⟩ : ∃ k, b / 64 = k + 1 := ⟨b / 64 - 1, by omega_using [hl']⟩
    have hA := stores16_run q b hq (b % 64 / 16) (4 * (b / 64)) u (by omega_using []) h0 h1 hw
    have hB := stores4_run q b hq (b % 16 / 4) (4 * (b / 16))
      ({ u with mem := zeroOn (q.setWidth 64) (16 * (4 * (b / 64))) (16 * (4 * (b / 64) + b % 64 / 16)) u.mem } :
        State) (by omega_using [hb]) (fun h => h2 (by omega_using [h])) h1 hw
    have eA : execBlock isa (stores16 (4 * (b / 64)) (b % 64 / 16) ++ stores4 (4 * (b / 16)) (b % 16 / 4)) u =
        some ({ u with mem := zeroOn (q.setWidth 64) (64 * (k + 1)) b u.mem },
          tr16 q (4 * (b / 64)) (b % 64 / 16) ++ tr4 q (4 * (b / 16)) (b % 16 / 4)) := by
      rw [execBlock_append, hA, Option.bind_some, hB]
      simp only [Option.map_some]
      rw [show 4 * (4 * (b / 16)) = 16 * (4 * (b / 64) + b % 64 / 16) by omega_using [],
        zeroOn_zeroOn _ (by omega_using []) (by omega_using [hb]),
        show 16 * (4 * (b / 64)) = 64 * (k + 1) by omega_using [hk],
        show 4 * (4 * (b / 16) + b % 16 / 4) = b by omega_using [hb]]
    obtain ⟨u', eL, hm, hc, kL⟩ := zeroLoop_run q b k hq (by omega_using [hk])
      { u with mem := zeroOn (q.setWidth 64) (64 * (k + 1)) b u.mem } h0 h1 hw
    have eL' : Exec isa (zeroLoop (b / 64)) { u with mem := zeroOn (q.setWidth 64) (64 * (k + 1)) b u.mem }
        ([] ++ (loopTr q k ++ [])) u' := by rw [hk]; exact eL
    rw [show b / 64 - 1 = k by omega_using [hk]]
    refine ⟨u', .seq (.block eA) eL', ?_, (WKeep.mem u _).trans kL, .inl hc⟩
    rw [hm]
    exact zeroOn_zeroOn' (a := 0) (b := 64 * (k + 1)) (c := b) _ (by omega_using [])
      (by omega_using [hk]) _
  · exact ⟨_, .block (zeroFrame_run q b hq hb u h0 h2 h1 hw), rfl, WKeep.mem u _, .inr rfl⟩

/-- The trace of `wipe cs` from `esp = p`. -/
def wipeTr : List Nat → BitVec 32 → List Leak
  | [], _ => []
  | b :: bs, p => frameTrP (p - BitVec.ofNat 32 b) b ++ wipeTr bs (p - BitVec.ofNat 32 b)

/-- How many unknowns the frames of `wipe cs` use when they are released. -/
def wipeK : List Nat → Nat
  | [] => 0
  | b :: bs => wipeK bs + b / 2

/-- What `wipe cs` from `esp` at `p`, from the unknowns `U`, leaves in the
`cs.sum` bytes below `p`: zero, or what replaces a byte of a released frame
(`lose`). A function of `p` and `U` alone. -/
def wipeZ : List Nat → Addr → (Nat → BitVec 32) → Addr → BitVec 8
  | [], _, _, _ => 0
  | b :: bs, p, U, x =>
    if (x - (p - BitVec.ofNat 64 b)).toNat < b then
      lose (fun _ => 0) (p - BitVec.ofNat 64 b) b (fun n => U (n + wipeK bs)) x
    else wipeZ bs (p - BitVec.ofNat 64 b) U x

/-- The memory `wipe cs` leaves from `esp` at `p`, the unknowns `U` and the
memory `m`: `wipeZ` below `p`, `m` elsewhere. -/
def wipeMem (cs : List Nat) (p : Addr) (U : Nat → BitVec 32) (m : Mem) : Mem :=
  fun x => if (x - (p - BitVec.ofNat 64 cs.sum)).toNat < cs.sum then wipeZ cs p U x else m x

theorem wipeMem_nil (p : Addr) (U : Nat → BitVec 32) (m : Mem) : wipeMem [] p U m = m := by
  funext x; simp [wipeMem]

/-- A frame of the wipe, then the frames below it. -/
theorem wipeMem_cons (p : Addr) (b : Nat) (bs : List Nat) (U : Nat → BitVec 32) (m : Mem)
    (h : b + bs.sum ≤ 2 ^ 64) :
    lose (wipeMem bs (p - BitVec.ofNat 64 b) U (zeroOn (p - BitVec.ofNat 64 b) 0 b m))
      (p - BitVec.ofNat 64 b) b (fun n => U (n + wipeK bs)) = wipeMem (b :: bs) p U m := by
  have e1 : p - BitVec.ofNat 64 b - BitVec.ofNat 64 bs.sum = p - BitVec.ofNat 64 (b + bs.sum) := by
    rw [BitVec.ofNat_add, BitVec.sub_sub]
  have e2 : p - BitVec.ofNat 64 b = p - BitVec.ofNat 64 (b + bs.sum) + BitVec.ofNat 64 bs.sum := by
    rw [← e1, BitVec.sub_add_cancel]
  funext x
  have e := Offset.lt_iff x (p - BitVec.ofNat 64 (b + bs.sum)) (d := bs.sum) (n := b) (by omega_using [h])
  simp only [wipeMem, wipeZ, lose, zeroOn, List.sum_cons, Nat.zero_le, true_and, e1]
  rw [e2]
  generalize (x - (p - BitVec.ofNat 64 (b + bs.sum) + BitVec.ofNat 64 bs.sum)).toNat = r at e ⊢
  generalize (x - (p - BitVec.ofNat 64 (b + bs.sum))).toNat = d at e ⊢
  repeat' split
  all_goals first | (exfalso; omega) | rfl

/-- What `wipe cs` from `u` leaves in `u'`: `wipeMem` in memory, `wipeK cs`
unknowns used, and everything else but `ecx` and the flags as it was. -/
structure WipeOk (cs : List Nat) (u u' : State) : Prop where
  mem : u'.mem = wipeMem cs ((u.gpr .esp).setWidth 64) u.unknowns u.mem
  uk : u'.unknowns = fun n => u.unknowns (n + wipeK cs)
  rd : u'.rd = u.rd
  wr : u'.wr = u.wr
  gpr : ∀ r, r ≠ .ecx → u'.gpr r = u.gpr r
  xmm : u'.xmm = u.xmm
  mm : u'.mm = u.mm
  mmx : u'.mmx = u.mmx
  mxcsr : u'.mxcsr = u.mxcsr
  mcdt : u'.mcdt = u.mcdt

/-- `wipe cs` leaves `wipeMem` in memory, uses `wipeK cs` unknowns, and
changes nothing else but `ecx` and the flags, with `xmm0` zero, and `ecx`
too if a frame is not a multiple of 16 bytes. -/
theorem wipe_run : ∀ (cs : List Nat) (u : State), (∀ b ∈ cs, 0 < b ∧ b < 4096 ∧ b % 4 = 0) →
    cs.sum ≤ (u.gpr .esp).toNat → u.xmm .xmm0 = 0 → (∀ b ∈ cs, b % 16 ≠ 0 → u.gpr .ecx = 0) →
    ∃ u', Exec isa (wipe cs) u (wipeTr cs (u.gpr .esp)) u' ∧ WipeOk cs u u'
  | [], u, _, _, _, _ => by
    refine ⟨u, .block rfl, ⟨by simp only [wipeMem_nil], by simp only [wipeK, Nat.add_zero], rfl, rfl,
      fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | b :: bs, u, hv, hs, h0, h2 => by
    obtain ⟨hb0, hb1, hb4⟩ := hv b List.mem_cons_self
    simp only [List.sum_cons] at hs
    have hp := (u.gpr .esp).isLt
    have hq : (u.gpr .esp - BitVec.ofNat 32 b).toNat = (u.gpr .esp).toNat - b := sub_toNat (by omega_using [hs])
    have hQ : (u.gpr .esp - BitVec.ofNat 32 b).setWidth 64 = (u.gpr .esp).setWidth 64 - BitVec.ofNat 64 b :=
      Taint.sub_setWidth (by omega_using [hs])
    have hpush : isa.push (.alloc b) u = some (allocFrame b u) := by
      simp only [isa, push, hb0, (show b ≤ frameMax by unfold frameMax; omega_using [hb1]), hb4, show b ≤ (u.gpr .esp).toNat by omega_using [hs], and_self, ite_true]
      rfl
    obtain ⟨s₂, hblk, m₂, k₂, c₂⟩ := zeroFrameP_run (u.gpr .esp - BitVec.ofNat 32 b) b
      (by omega_using [hq, hp, hs]) hb4 (allocFrame b u) h0
      (fun h => (allocFrame_gpr b u (by decide)).trans (h2 b List.mem_cons_self h))
      (allocFrame_esp b u) List.mem_cons_self
    have hs₂sp : s₂.gpr .esp = u.gpr .esp - BitVec.ofNat 32 b := by
      rw [k₂.gpr .esp (by decide)]; exact allocFrame_esp b u
    obtain ⟨s₃, he, ok₃⟩ := wipe_run bs s₂ (fun b' h => hv b' (List.mem_cons_of_mem _ h))
      (by rw [hs₂sp, hq]; omega_using [hs]) (by rw [k₂.xmm]; exact h0)
      (fun b' h' h => by
        rcases c₂ with c | c
        · exact c
        · rw [c]; exact (allocFrame_gpr b u (by decide)).trans (h2 b' (List.mem_cons_of_mem _ h') h))
    have sp₃ : s₃.gpr .esp = u.gpr .esp - BitVec.ofNat 32 b := by rw [ok₃.gpr .esp (by decide), hs₂sp]
    have wr₃ : s₃.wr = (allocFrame b u).wr := by rw [ok₃.wr, k₂.wr]
    have hpop : isa.pop (.free b) (allocFrame b u) s₃ = some { freed b s₃ with
        mem := lose s₃.mem ((s₃.gpr .esp).setWidth 64) b s₃.unknowns
        unknowns := fun n => s₃.unknowns (n + b / 2) } := by
      simp only [isa, pop]
      refine ite_eq_left ⟨hb0, (show b ≤ frameMax by unfold frameMax; omega_using [hb1]), hb4, by rw [sp₃, allocFrame_esp], wr₃, ?_⟩
      simp
    have ef := Exec.frame (M := isa) (i := Instr.alloc b) (j := Instr.free b) hpush (.seq hblk he) hpop
    rw [show (isa.addrs (.alloc b) u).map Leak.addr = [] from rfl, List.nil_append,
      show (isa.addrs (.free b) s₃).map Leak.addr = [] from rfl, List.append_nil, hs₂sp] at ef
    refine ⟨_, by simpa only [wipe, wipeTr] using ef, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · have hz := wipeMem_cons ((u.gpr .esp).setWidth 64) b bs u.unknowns u.mem (by omega_using [hs, hp])
      rw [← hQ] at hz
      show lose s₃.mem ((s₃.gpr .esp).setWidth 64) b s₃.unknowns = _
      rw [ok₃.mem, ok₃.uk, hs₂sp, sp₃, m₂, k₂.uk]
      exact hz
    · show (fun n => s₃.unknowns (n + b / 2)) = _
      rw [ok₃.uk, k₂.uk]
      funext n
      show u.unknowns (n + b / 2 + wipeK bs) = u.unknowns (n + (wipeK bs + b / 2))
      congr 1; omega_using []
    · show s₃.rd = u.rd
      rw [ok₃.rd, k₂.rd]; rfl
    · show s₃.wr.tail = u.wr
      rw [wr₃]; rfl
    · intro r hr
      show (s₃.setReg .esp (s₃.gpr .esp + BitVec.ofNat 32 b)).gpr r = u.gpr r
      by_cases he : r = .esp
      · subst he; rw [RegUpd.gpr_setReg_self, sp₃, BitVec.sub_add_cancel]
      · rw [RegUpd.gpr_setReg_of_ne _ _ he, ok₃.gpr r hr, k₂.gpr r hr]; exact allocFrame_gpr b u he
    · show s₃.xmm = u.xmm
      rw [ok₃.xmm, k₂.xmm]; rfl
    · show s₃.mm = u.mm
      rw [ok₃.mm, k₂.mm]; rfl
    · show s₃.mmx = u.mmx
      rw [ok₃.mmx, k₂.mmx]; rfl
    · show s₃.mxcsr = u.mxcsr
      rw [ok₃.mxcsr, k₂.mxcsr]; rfl
    · show s₃.mcdt = u.mcdt
      rw [ok₃.mcdt, k₂.mcdt]; rfl

theorem chunksAux_spec : ∀ f n, n / 4080 < f →
    (chunksAux f n).sum = n ∧ ∀ b ∈ chunksAux f n, 0 < b ∧ b ≤ 4080 ∧ (n % 4 = 0 → b % 4 = 0)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => ⟨rfl, fun _ h => by simp [chunksAux] at h⟩
  | f + 1, n + 1, h => by
    simp only [chunksAux]
    split
    · exact ⟨by simp, fun b hb => by simp at hb; subst hb; omega_arith⟩
    · obtain ⟨hs, hv⟩ := chunksAux_spec f (n + 1 - 4080) (by omega_arith)
      refine ⟨by rw [List.sum_cons, hs]; omega_arith, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · omega_using []
      · have := hv b hb; omega_using [this]

theorem chunks_sum (n : Nat) : (chunks n).sum = n := (chunksAux_spec _ n (by omega_using [])).1

theorem chunks_valid {n : Nat} (h4 : n % 4 = 0) : ∀ b ∈ chunks n, 0 < b ∧ b < 4096 ∧ b % 4 = 0 :=
  fun b hb => by have := (chunksAux_spec _ n (by omega_using [])).2 b hb; omega_using [h4, this]

/-- What `zeroRegs cs` leaves from `w`: `xmm0` zero, `ecx` zero if a frame
of `cs` is not a multiple of 16 bytes, and every other register, the flags,
the memory, the regions, the unknowns and what `Exec.keep` keeps as they were. -/
theorem zeroRegs_run (cs : List Nat) (w : State) :
    ∃ w₀, execBlock isa (zeroRegs cs) w = some (w₀, []) ∧ w₀.mem = w.mem ∧ w₀.rd = w.rd ∧
      w₀.wr = w.wr ∧ w₀.unknowns = w.unknowns ∧ (∀ r, r ≠ .ecx → w₀.gpr r = w.gpr r) ∧
      w₀.mm = w.mm ∧ w₀.mmx = w.mmx ∧ w₀.mxcsr = w.mxcsr ∧ w₀.mcdt = w.mcdt ∧
      w₀.xmm .xmm0 = 0 ∧ (∀ b ∈ cs, b % 16 ≠ 0 → w₀.gpr .ecx = 0) := by
  unfold zeroRegs
  split
  · rename_i h
    refine ⟨w.setXmm .xmm0 0, by simp [execBlock, isa, reduceExec, XOp.exec, XBinOp.eval, addrs],
      rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, by simp [State.setXmm], fun b hb h16 => ?_⟩
    have := List.all_eq_true.mp h b hb
    simp only [beq_iff_eq] at this
    exact absurd this h16
  · refine ⟨(w.setXmm .xmm0 0).setReg .ecx 0,
      by simp [execBlock, isa, reduceExec, XOp.exec, XBinOp.eval, addrs, readSrc, srcAddrs],
      rfl, rfl, rfl, rfl, fun r hr => ?_, rfl, rfl, rfl, rfl, by simp [State.setXmm, State.setReg],
      fun _ _ _ => RegUpd.gpr_setReg_self _ .ecx 0⟩
    simp [State.setXmm, State.setReg, hr]

/-- `wipeBelow n` from `w` leaves `wipeMem` in the memory and changes
nothing else that `Ends` reads, with a trace of `esp` alone. -/
theorem wipeBelow_run {n : Nat} (hn : FrameOk n) (w : State) (hsp : n ≤ (w.gpr .esp).toNat) :
    ∃ u, Exec isa (wipeBelow n) w ([] ++ wipeTr (chunks n) (w.gpr .esp)) u ∧
      u.rd = w.rd ∧ u.wr = w.wr ∧ (∀ r, r ≠ .ecx → u.gpr r = w.gpr r) ∧
      u.mm = w.mm ∧ u.mmx = w.mmx ∧ u.mxcsr = w.mxcsr ∧ u.mcdt = w.mcdt ∧
      u.mem = wipeMem (chunks n) ((w.gpr .esp).setWidth 64) w.unknowns w.mem := by
  obtain ⟨w₀, hb, m, rd, wr, uk, g, mm, mmx, mx, mc, x0, cx⟩ := zeroRegs_run (chunks n) w
  obtain ⟨u, he, ok⟩ := wipe_run (chunks n) w₀ (chunks_valid hn.2)
    (by rw [chunks_sum, g .esp (by decide)]; exact hsp) x0 cx
  rw [g .esp (by decide)] at he
  refine ⟨u, .seq (.block hb) he, ok.rd.trans rd, ok.wr.trans wr,
    fun r hr => (ok.gpr r hr).trans (g r hr), ok.mm.trans mm, ok.mmx.trans mmx, ok.mxcsr.trans mx,
    ok.mcdt.trans mc, ?_⟩
  rw [ok.mem, g .esp (by decide), uk, m]

/-- `wipeMem (chunks n)` below `e` changes only the `n` bytes below `e`. -/
theorem wipeMem_frame {e : BitVec 32} {n : Nat} (hn : n ≤ e.toNat) (U : Nat → BitVec 32) (m : Mem) :
    Frame [below e n] m (wipeMem (chunks n) (e.setWidth 64) U m) := by
  intro x hx
  have hb := hx _ (List.mem_singleton_self _)
  simp only [Region.Contains, Taint.sub_setWidth hn] at hb
  simp only [wipeMem, chunks_sum]
  split
  · next h => exfalso; omega_using [hb, h]
  · rfl

/-- `wipeMem (chunks n)` within the `n` bytes below `e`: a function of `e`
and `U` alone. -/
theorem wipeMem_below {e : BitVec 32} {n : Nat} (hn : n ≤ e.toNat) (U : Nat → BitVec 32) (m : Mem) {x : Addr}
    (hx : (below e n).Contains x 1) : wipeMem (chunks n) (e.setWidth 64) U m x = wipeZ (chunks n) (e.setWidth 64) U x := by
  simp only [Region.Contains, Taint.sub_setWidth hn] at hx
  simp only [wipeMem, chunks_sum]
  split
  · rfl
  · next h => exfalso; omega_using [hx, h]

/-- What a run of `scrubAll rb n c` from `s` leaves, after `c`'s run to `w`
and the wipe's to `v'`. -/
structure ScrubFOk (rb n : Nat) (s w v' u : State) : Prop where
  tail : TailOk rb v' u
  rd : v'.rd = s.rd
  wr : v'.wr = s.wr
  gpr : ∀ r, r ≠ .ecx → v'.gpr r = w.gpr r
  keep : v'.mm = w.mm ∧ v'.mmx = w.mmx ∧ v'.mxcsr = w.mxcsr ∧ v'.mcdt = w.mcdt
  mem : v'.mem = wipeMem (chunks n) ((s.gpr .esp).setWidth 64) w.unknowns w.mem
  below : Frame (s.wr ++ [below (s.gpr .esp) n]) s.mem w.mem

/-- A run of `scrubAll rb n c` from `s`, after `c`'s run to `w`: what it leaks
after `c`'s trace is the wipe's, a function of `esp` alone. -/
theorem scrubAll_run {rb n : Nat} (hrb : rb = 0 ∨ rb = 32 ∨ rb = 64) (hn : FrameOk n) {c : Prog isa}
    (hns : NoSp c) (hd : stackUse c ≤ n) {s w : State} {t : List Leak} (hsp : n ≤ (s.gpr .esp).toNat)
    (he : Exec isa c s t w) :
    ∃ v' u, Exec isa (scrubAll rb n c) s (t ++ (([] ++ wipeTr (chunks n) (s.gpr .esp)) ++ [])) u ∧
      ScrubFOk rb n s w v' u := by
  obtain ⟨hrd, hwr⟩ := Exec.rdwr he
  have hp : w.gpr .esp = s.gpr .esp := Exec.gpr hns he
  have hfs := Frame.below_mono (Exec.frameSp he hns (Nat.le_trans hd hsp)) hd hsp
  obtain ⟨v', hv, vrd, vwr, vreg, vk₁, vk₂, vk₃, vk₄, vm⟩ := wipeBelow_run hn w (hp ▸ hsp)
  obtain ⟨u, hb, ok⟩ := tail_run hrb v'
  rw [hp] at hv vm
  exact ⟨v', u, .seq he (.seq hv (.block hb)), ⟨ok, vrd.trans hrd, vwr.trans hwr, vreg, ⟨vk₁, vk₂, vk₃, vk₄⟩, vm,
    hfs⟩⟩

/-- `scrubAll rb stack c` meets the contract of `c`, whose frames and calls,
and those of the functions it calls indirectly, use at most the `stack`
bytes the contract reserves, which never writes `esp`, calls indirectly only
functions whose addresses two runs that agree on what is public agree on
(`hni`), has no MMX instruction, and whose postcondition reads the memory on
return only within the buffers, and returns without secret residue. -/
theorem Verified.scrubAllT {A : Abi isa} (hA : ScrubAbi A) {sig : Sig}
    {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {c : Prog isa}
    (hv : Verified target c (sig.contract A pre post wa stack leak)) (hns : NoSp c)
    (hd : stackUse c ≤ stack)
    (hni : ∀ s₁ s₂, A.pub s₁ s₂ → ∀ n ∈ inames c, isa.fnAddr s₁ n = isa.fnAddr s₂ n)
    (hm : c.allInstrs (fun i => !i.isMmx) = true)
    (hn : FrameOk stack) {rb : Nat} (e : rb = sig.retBits A.ptrBits)
    (hpost : PostOut (sig.contract A pre post wa stack leak) rb) :
    Verified target (Impl.Scrub.X86.scrubAll rb stack c) (sig.contract A pre post wa stack leak) ∧
      NoResidue (Impl.Scrub.X86.scrubAll rb stack c) (sig.contract A pre post wa stack leak) rb := by
  have hrb : rb = 0 ∨ rb = 32 ∨ rb = 64 := by rw [e, hA.ptrBits]; exact retBits_cases sig
  have h0 : stack ≠ 0 := by have := hn.1; omega
  -- Every run is `c`'s run, then the wipe and the tail.
  have run : ∀ {s u : State} {T : List Leak}, (sig.contract A pre post wa stack leak).pre s →
      Exec isa (Impl.Scrub.X86.scrubAll rb stack c) s T u → ∃ t w v', Exec isa c s t w ∧
        T = t ++ (([] ++ wipeTr (chunks stack) (s.gpr .esp)) ++ []) ∧
        ScrubFOk rb stack s w v' u := by
    intro s u T hs h
    cases h with
    | seq a b =>
      rename_i w t₁ t₂
      obtain ⟨v', u', hu', facts⟩ := scrubAll_run hrb hn hns hd (contract_pre_scrub hA hs h0).1 a
      obtain ⟨hT, rfl⟩ := Exec.det (Exec.seq a b) hu'
      exact ⟨t₁, w, v', a, hT, facts⟩
  -- The calling convention, from `c`'s.
  have abi_of : ∀ {s w v' u : State}, stack ≤ (s.gpr .esp).toNat → abiPreserved s w →
      ScrubFOk rb stack s w v' u → abiPreserved s u := by
    intro s w v' u hsp habi ok
    refine ⟨fun r hr => ?_, ?_⟩
    · obtain ⟨h0, h1, h2⟩ := saved_ne hr
      rw [ok.tail.gpr r h0 h1 h2, ok.gpr r h1]; exact habi.1 r hr
    · rw [ok.tail.mem, ok.mem, (wipeMem_frame hsp _ _).readW (Region.contains_self _ _) (ret_slot_disjoint hsp)
        (by decide)]
      exact habi.2
  refine ⟨⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ u₁ u₂ p₁ p₂ hp e₁ e₂ => ?_, hv.2.2⟩, ?_⟩
  · obtain ⟨t, w, he, habi, hq⟩ := hv.1 s hs
    obtain ⟨hsp, hdis⟩ := contract_pre_scrub hA hs h0
    obtain ⟨v', u, hu, ok⟩ := scrubAll_run hrb hn hns hd hsp he
    refine ⟨_, u, hu, abi_of hsp habi ok, hpost s w u hs hq (fun x ⟨r, hr, hx⟩ => ?_) ?_⟩
    · rw [ok.tail.mem, ok.mem]; exact wipeMem_frame hsp _ _ x fun r' hr' hb => by
        rw [List.mem_singleton.mp hr'] at hb; exact hdis r hr x hb hx
    · rw [ok.tail.lo, ok.gpr .edx (by decide), ok.gpr .eax (by decide)]
  · obtain ⟨a₁, w₁, -, x₁, rfl, -⟩ := run p₁ e₁
    obtain ⟨a₂, w₂, -, x₂, rfl, -⟩ := run p₂ e₂
    rw [hv.2.1 s₁ s₂ a₁ a₂ w₁ w₂ p₁ p₂ hp x₁ x₂, contract_pub_sp hA hp]
  · intro s₁ s₂ t₁ t₂ u₁ u₂ p₁ p₂ hp ho hu e₁ e₂
    obtain ⟨a₁, w₁, v₁', x₁, -, ok₁⟩ := run p₁ e₁
    obtain ⟨a₂, w₂, v₂', x₂, -, ok₂⟩ := run p₂ e₂
    have osp : s₁.gpr .esp = s₂.gpr .esp := contract_pub_sp hA hp
    have hsp₁ := (contract_pre_scrub hA p₁ h0).1
    have hsp₂ := (contract_pre_scrub hA p₂ h0).1
    -- The two runs of `c` leak the same trace, so end with the same unknowns.
    have hw : w₁.unknowns = w₂.unknowns :=
      (Exec.path x₁ (r₁ := []) (r₂ := []) x₂ hns osp (hni s₁ s₂ (contract_pub hp))
        (by rw [hv.2.1 s₁ s₂ a₁ a₂ w₁ w₂ p₁ p₂ hp x₁ x₂]) hu).2
    -- Each run keeps what the calling convention preserves.
    have ends : ∀ {s w v' u : State} {t : List Leak}, (sig.contract A pre post wa stack leak).pre s →
        Exec isa c s t w → ScrubFOk rb stack s w v' u → Ends rb s u := by
      intro s w v' u t hs x ok
      obtain ⟨t', w', a', habi, -⟩ := hv.1 s hs
      obtain ⟨-, rfl⟩ := Exec.det x a'
      obtain ⟨k₁, k₂, k₃, k₄⟩ := Exec.keep x (noMmx_instrs hm)
      exact Ends.of_tail ok.tail ok.rd ok.wr (fun r hr => by
          rw [ok.gpr r (saved_ne hr).2.1]; exact habi.1 r hr)
        ⟨ok.keep.1.trans k₁, ok.keep.2.1.trans k₂, ok.keep.2.2.1.trans k₃, ok.keep.2.2.2.trans k₄⟩
    refine Ends.outside ho (ends p₁ x₁ ok₁) (ends p₂ x₂ ok₂) fun x hx => ?_
    rw [ok₁.tail.mem, ok₂.tail.mem, ok₁.mem, ok₂.mem]
    by_cases hb : (below (s₁.gpr .esp) stack).Contains x 1
    · rw [wipeMem_below hsp₁ _ _ hb, wipeMem_below hsp₂ _ _ (osp ▸ hb), osp, hw]
    · have hb₂ : ¬ (below (s₂.gpr .esp) stack).Contains x 1 := osp ▸ hb
      have nb : ∀ {s : State}, ¬ (below (s.gpr .esp) stack).Contains x 1 →
          ∀ r' ∈ [below (s.gpr .esp) stack], ¬ r'.Contains x 1 := fun h r' hr' => by
        rw [List.mem_singleton.mp hr']; exact h
      rw [wipeMem_frame hsp₁ _ _ x (nb hb), wipeMem_frame hsp₂ _ _ x (nb hb₂),
        ok₁.below x fun r hr => by
          rcases List.mem_append.mp hr with hr | hr
          · exact hx r (List.mem_append_right _ hr)
          · exact nb hb r hr,
        ok₂.below x fun r hr => by
          rcases List.mem_append.mp hr with hr | hr
          · exact hx r (List.mem_append_right _ (ho.2.1 ▸ hr))
          · exact nb hb₂ r hr]
      exact ho.2.2.2.2.2.2.2.2.2.2.2.2.2 x hx

/-- `Verified.scrubAllT` for code that makes no indirect call. -/
theorem Verified.scrubAll {A : Abi isa} (hA : ScrubAbi A) {sig : Sig}
    {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {c : Prog isa}
    (hv : Verified target c (sig.contract A pre post wa stack leak)) (hns : NoSp c)
    (hd : stackUse c ≤ stack) (hni : noIcall c = true) (hm : c.allInstrs (fun i => !i.isMmx) = true)
    (hn : FrameOk stack) {rb : Nat} (e : rb = sig.retBits A.ptrBits)
    (hpost : PostOut (sig.contract A pre post wa stack leak) rb) :
    Verified target (Impl.Scrub.X86.scrubAll rb stack c) (sig.contract A pre post wa stack leak) ∧
      NoResidue (Impl.Scrub.X86.scrubAll rb stack c) (sig.contract A pre post wa stack leak) rb :=
  Verified.scrubAllT hA hv hns hd (fun _ _ _ n hn => by rw [inames_of_noIcall hni] at hn; cases hn) hm hn e hpost

/-- The functions of the tables have the same addresses in two runs that
agree on what is public. -/
theorem tables_pub_fnAddr {A : Abi isa} {sig : Sig} {ts : List (String × List FnTable)}
    {s₁ s₂ : State} (h : (A.withTables sig ts).pub s₁ s₂) :
    ∀ f ∈ tableFns ts, isa.fnAddr s₁ f = isa.fnAddr s₂ f := by
  intro f hf
  cases ts with
  | nil => simp [tableFns] at hf
  | cons t ts => exact h.2.1 f hf

/-- Code that calls indirectly only the functions of its tables
(`tablesCall`) calls only functions whose addresses two runs that agree on
what is public agree on. -/
theorem tablesCall_fnAddr {c : Prog isa} {ts : List (String × List FnTable)} (h : tablesCall c ts = true)
    {A : Abi isa} {sig : Sig} :
    ∀ s₁ s₂, (A.withTables sig ts).pub s₁ s₂ → ∀ n ∈ inames c, isa.fnAddr s₁ n = isa.fnAddr s₂ n :=
  fun _ _ hp n hn => tables_pub_fnAddr hp n (by simpa using List.all_eq_true.mp h n hn)

/-! ## Registrations -/

theorem tail_all (rb : Nat) : (tail rb).all (fun i => !isa.writesSp i) = true := by
  unfold tail retFix
  split
  · rfl
  · split <;> rfl

theorem stores16_all : ∀ k n, (stores16 k n).all (fun i => !isa.writesSp i) = true
  | _, 0 => rfl
  | k, n + 1 => by simp only [stores16, List.all_cons, stores16_all (k + 1) n, Bool.and_true]; rfl

theorem stores4_all : ∀ k n, (stores4 k n).all (fun i => !isa.writesSp i) = true
  | _, 0 => rfl
  | k, n + 1 => by simp only [stores4, List.all_cons, stores4_all (k + 1) n, Bool.and_true]; rfl

theorem zeroFrameP_all (b : Nat) : (zeroFrameP b).all (fun i => !isa.writesSp i) = true := by
  unfold zeroFrameP
  split
  · simp only [Code.all, zeroLoop, List.all_append, stores16_all, stores4_all, Bool.true_and]
    rfl
  · simp only [Code.all, zeroFrame, List.all_append, stores16_all, stores4_all, Bool.and_true]

theorem wipe_all : ∀ cs, (wipe cs).all (fun i => !isa.writesSp i) = true
  | [] => rfl
  | b :: bs => by
    rw [wipe, Code.all, Code.all, zeroFrameP_all, wipe_all bs]
    rfl

theorem zeroRegs_all (cs : List Nat) : (zeroRegs cs).all (fun i => !isa.writesSp i) = true := by
  unfold zeroRegs; split <;> rfl

/-! ## The frame pointer

The cleanup never writes `ebp`. -/

theorem tail_fpOk (rb : Nat) : fpOk (.block (tail rb)) = true := by
  unfold tail retFix
  split
  · rfl
  · split <;> rfl

theorem stores_leave (k n k' n' : Nat) : ∀ i ∈ stores16 k n ++ stores4 k' n',
    i.leavesFpK = true ∧ isa.savesFp i = false := by
  intro i hi
  rw [List.mem_append] at hi
  rcases hi with hi | hi
  · induction n generalizing k with
    | zero => cases hi
    | succ n ih =>
      rcases List.mem_cons.mp hi with rfl | hi
      exacts [⟨rfl, rfl⟩, ih (k + 1) hi]
  · induction n' generalizing k' with
    | zero => cases hi
    | succ n ih =>
      rcases List.mem_cons.mp hi with rfl | hi
      exacts [⟨rfl, rfl⟩, ih (k' + 1) hi]

theorem zeroFrameP_fpOk (b : Nat) : fpOk (zeroFrameP b) = true := by
  unfold zeroFrameP
  split
  · rw [fpOk_seq, fpOk_block (stores_leave _ _ _ _)]; rfl
  · exact fpOk_block (stores_leave _ _ _ _)

theorem wipe_fpOk : ∀ cs, fpOk (wipe cs) = true
  | [] => rfl
  | b :: bs => fpOk_frame (by rw [fpOk_seq, zeroFrameP_fpOk, wipe_fpOk bs]; rfl)

theorem zeroRegs_fpOk (cs : List Nat) : fpOk (.block (zeroRegs cs)) = true := by
  unfold zeroRegs; split <;> rfl

/-- Code that leaves the frame pointer to frame records still does with more code after it that does. -/
theorem fpSafe_seq {c d : Prog isa} (h : c.fpSafe isa.KeepsFp isa.setsFp isa.savesFp false) (hd : fpOk d = true) :
    (Code.seq c d).fpSafe isa.KeepsFp isa.setsFp isa.savesFp false := ⟨h, fpSafe_of_fpOk hd⟩

/-- The code as emitted, `c` and then its cleanup (`scrub`), leaves the frame pointer to frame records as `c` does. -/
theorem scrub_fpSafe {c : Prog isa} (rb : Nat) (h : fpOk c = true) :
    (scrub rb c).fpSafe isa.KeepsFp isa.setsFp isa.savesFp false := fpSafe_seq (fpSafe_of_fpOk h) (tail_fpOk rb)

/-- `scrubAll`'s cleanup leaves the frame pointer to frame records where `c` does. -/
theorem scrubAll_fpOk {c : Prog isa} (rb W : Nat) (h : fpOk c = true) : fpOk (scrubAll rb W c) = true := by
  rw [scrubAll, fpOk_seq, h, wipeBelow, fpOk_seq, fpOk_seq, zeroRegs_fpOk, wipe_fpOk, tail_fpOk]; rfl

theorem scrubAll_fpSafe {c : Prog isa} (rb W : Nat) (h : fpOk c = true) :
    (scrubAll rb W c).fpSafe isa.KeepsFp isa.setsFp isa.savesFp false := fpSafe_of_fpOk (scrubAll_fpOk rb W h)

end VG.X86.Scrub
