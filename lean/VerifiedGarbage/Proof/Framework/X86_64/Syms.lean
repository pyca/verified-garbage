module

import VerifiedGarbage.Proof.Framework.X86_64.Taint
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.TCB.X86_64.Isa
import VerifiedGarbage.Proof.Framework.X86_64.Masked
import VerifiedGarbage.Proof.Framework.X86_64.Reduce

/-!
# x86-64: the addresses of statics never change

No instruction, call, return or frame changes `State.syms`, the addresses of
the statics the code names (`leaSym`), so neither does a run (`Exec.syms`):
`WP.mono_syms` lets a proof use that the state after some code names the
same addresses as before it.
-/

@[expose] public section

namespace VG.X86_64

theorem setReg_syms (s : State) (r : Reg) (v : BitVec 64) : (s.setReg r v).syms = s.syms := rfl

/-- An instruction changes neither the statics' addresses, the unknowns, nor
the regions. -/
theorem exec_ctx {i : Instr} {s s' : State} (h : exec i s = some s') :
    s'.syms = s.syms ∧ s'.unknowns = s.unknowns ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  cases i with
  | store m r | storeImm m _ | storeImm8 m _ | store32 m r | store8 m r | store16 m r | movdquStore m r | movupsStore m r | vextracti128Store m r _ | vmovdStore m r | vmovqStore m r | stmxcsr m
  | kmovqStore m r | evStore128 m r =>
    simp only [reduceExec, State.store64, State.store32, State.store8, State.store16, State.store128] at h
    split at h <;> cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  | vmovdquStore len m r =>
    cases len <;> simp only [reduceExec, State.store128, State.store256] at h <;> split at h <;> cases h <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | vmovdqu32Store m r | e5Store m r | e5Store32 m r =>
    simp only [reduceExec, State.store512] at h; split at h <;> cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  | aluStore op m r => obtain ⟨_, _, _, _, _, _, rfl⟩ := Taint.execAluStore_some h; exact ⟨rfl, rfl, rfl, rfl⟩
  | orStoreImm m v => obtain ⟨_, _, _, _, _, _, rfl⟩ := Taint.execAluStore_some (op := .or) (b := v.signExtend 64) h; exact ⟨rfl, rfl, rfl, rfl⟩
  | incMem m => obtain ⟨_, _, _, _, _, _, rfl⟩ := Taint.execIncMem_some h; exact ⟨rfl, rfl, rfl, rfl⟩
  | decMem m => obtain ⟨_, _, _, _, _, _, rfl⟩ := Taint.execDecMem_some h; exact ⟨rfl, rfl, rfl, rfl⟩
  | movzxAh _ | movzxBh _ => simp only [reduceExec, execMovzxAh, execMovzxBh] at h; split at h <;> cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  | movdqaStore m r =>
    simp only [reduceExec, State.store128] at h
    split at h <;> [skip; cases h]
    split at h <;> cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  | cmpMem sz _ _ =>
    cases sz <;> simp only [reduceExec, Option.map_eq_some_iff] at h <;> obtain ⟨_, _, rfl⟩ := h <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | cmov32 _ _ _ =>
    simp only [reduceExec, execCmov32, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; exact ⟨rfl, rfl, rfl, rfl⟩
  | mov _ _ | mov32 _ _ | movzx8 _ _ | movzx16 _ _ | movsx16 _ _ | cmpMemImm _ _ | setcc _ _ | movupsLoad _ _ | movLow8 _ _ | movLow16 _ _ | movdquLoad _ _ | vbroadcasti128 _ _ | vmovqLoad _ _ | vpbroadcastqLoad _ _ | vmovdqu32Load _ _
  | vinserti128Load _ _ _ _ | vpbroadcastdLoad _ _ | vpmovzxbwLoad _ _ | addLoad16 _ _
  | vbroadcasti32x4 _ _ | vbroadcasti32x4H _ _ | zbcst _ _ _ _ | vpbroadcastdZ _ _ | vmovshdupLoad _ _ | zbcstd _ _ _ _ | vpmadd52Load _ _ _ _
  | kmovqLoad _ _ | kcmpLoad _ _ _ _ _ =>
    simp only [reduceExec, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; exact ⟨rfl, rfl, rfl, rfl⟩
  | vmovdquLoad len d m | vbinLoad _ len d _ m =>
    cases len <;> simp only [reduceExec, Option.map_eq_some_iff] at h <;> obtain ⟨_, _, rfl⟩ := h <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | alu op d src =>
    simp only [reduceExec, Taint.execAlu_eq, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, _, _, _, rfl⟩ := h; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | alu32 op d src =>
    simp only [reduceExec, Taint.execAlu32_eq, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, _, _, _, rfl⟩ := h; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | shift32 op _ n =>
    simp only [reduceExec, execShift32] at h
    split at h
    · cases op <;> simp only [Option.some.injEq] at h <;> subst h <;> exact ⟨rfl, rfl, rfl, rfl⟩
    · cases h
  | shift op _ n =>
    simp only [reduceExec, execShift] at h
    split at h
    · cases op <;> simp only [Option.some.injEq] at h <;> subst h <;> exact ⟨rfl, rfl, rfl, rfl⟩
    · cases h
  | rorx32 _ _ _ | rorx _ _ _ =>
    simp only [reduceExec, execRorx32, execRorx] at h
    split at h <;> [(simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, rfl⟩); cases h]
  | bitScan op _ _ =>
    simp only [reduceExec, execBitScan] at h
    cases op <;> simp only at h <;> (try split at h) <;> cases h <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | shld _ _ _ | btr _ _ | shl8 _ _ | bt32 _ _ =>
    simp only [reduceExec, execShld, execBtr, execShl8, execBt32] at h
    split at h <;> [(simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, rfl⟩); cases h]
  | ldmxcsr m =>
    simp only [reduceExec, Option.bind_eq_some_iff] at h; obtain ⟨_, _, h⟩ := h
    split at h <;> cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  | xop op => simp only [reduceExec, Option.some.injEq] at h; subst h; rw [Taint.XOp.exec_eq op s]; exact ⟨rfl, rfl, rfl, rfl⟩
  | vop op => simp only [reduceExec, Option.some.injEq] at h; subst h; rw [Taint.VOp.exec_eq op s]; exact ⟨rfl, rfl, rfl, rfl⟩
  | zop op => simp only [reduceExec, Option.some.injEq] at h; subst h; rw [Taint.ZOp.exec_eq op s]; exact ⟨rfl, rfl, rfl, rfl⟩
  | evMaskAddQ _ d _ _ =>
    simp only [reduceExec, Option.some.injEq] at h; subst h; cases d <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | eop op => simp only [reduceExec, Option.some.injEq] at h; subst h; rw [Taint.EOp.exec_eq op s]; exact ⟨rfl, rfl, rfl, rfl⟩
  | e5op op => simp only [reduceExec, Option.some.injEq] at h; subst h; rw [Taint.E5Op.exec_eq op s]; exact ⟨rfl, rfl, rfl, rfl⟩
  | evLoad d m | evMadd52Load _ d _ m | evBroadcastLoad d m | e5InsertLoad d _ m _ | e5Load d m | e5Broadcast d m =>
    simp only [reduceExec, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; cases d <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | evStore m r | e5ExtractStore m r _ =>
    simp only [reduceExec, State.store256] at h; split at h <;> cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  | kLoad k d m | kLoad8 k d m => simp only [reduceExec, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; exact ⟨rfl, rfl, rfl, rfl⟩
  | kStore m k r =>
    simp only [reduceExec, Option.map_eq_some_iff] at h; obtain ⟨_, h, rfl⟩ := h
    obtain ⟨_, rfl⟩ := State.storeMasked512_eq h; exact ⟨rfl, rfl, rfl, rfl⟩
  | kStore8 m k r =>
    simp only [reduceExec, Option.map_eq_some_iff] at h; obtain ⟨_, h, rfl⟩ := h
    obtain ⟨_, rfl⟩ := State.storeMasked512B_eq h; exact ⟨rfl, rfl, rfl, rfl⟩
  | epub op d => obtain ⟨_, _, _, _, rfl⟩ := exec_epub h; cases d <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | epubLoad op d m => obtain ⟨_, _, _, _, rfl⟩ := exec_epubLoad h; cases d <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | ekop op d k z => obtain ⟨_, _, _, _, rfl⟩ := exec_ekop h; cases d <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | emem op d m => obtain ⟨_, _, _, _, rfl⟩ := exec_emem h; cases d <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | ememTbl op d m n ws => obtain ⟨_, _, _, _, rfl⟩ := exec_ememTbl h; cases d <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | evMaskLoad8 w d k m => obtain ⟨_, _, _, _, rfl⟩ := exec_evMaskLoad8 h; cases d <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | evMaskStore8 m k r =>
    obtain ⟨_, h⟩ := exec_evMaskStore8 h
    obtain ⟨_, rfl⟩ := State.storeMasked512B_eq h; exact ⟨rfl, rfl, rfl, rfl⟩
  | vpblendmq d k _ _ =>
    cases k <;> simp only [reduceExec, reduceCtorEq, Option.some.injEq] at h <;> subst h <;> cases d <;>
      exact ⟨rfl, rfl, rfl, rfl⟩
  | kBroadcastLoad d k _ | kAddSubBcst _ d k _ _ =>
    cases k <;> simp only [reduceExec, reduceCtorEq, Option.map_eq_some_iff] at h <;>
      obtain ⟨_, _, rfl⟩ := h <;> cases d <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | kAddSub _ d k _ _ =>
    cases k <;> simp only [reduceExec, reduceCtorEq, Option.some.injEq] at h <;> subst h <;> cases d <;>
      exact ⟨rfl, rfl, rfl, rfl⟩
  | mulx hi lo src =>
    simp only [reduceExec, execMulx] at h; split at h
    · cases h
    · simp only [Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; exact ⟨rfl, rfl, rfl, rfl⟩
  | adcx d src | adox d src =>
    simp only [reduceExec, execAdcx, execAdox] at h; split at h
    · cases h
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h; obtain ⟨_, _, _, _, rfl⟩ := h; exact ⟨rfl, rfl, rfl, rfl⟩
  | cmov =>
    obtain ⟨_, c, -, -, rfl⟩ := Taint.execCmov_some h; cases c <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | aluTbl op d m n ws =>
    simp only [reduceExec] at h
    split at h <;> [skip; cases h]
    simp only [Taint.execAluW_eq, Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | vmovdquTbl d m n ws | vmovdqu32Tbl d m n ws | movdquTbl d m n ws => simp only [reduceExec] at h; split at h <;> cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  | push | pop | subRsp | addRsp | allocDyn | freeDyn | callr | callm =>
    simp only [reduceExec, reduceCtorEq] at h
  | _ => simp only [reduceExec, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, rfl⟩

theorem exec_syms {i : Instr} {s s' : State} (h : exec i s = some s') : s'.syms = s.syms :=
  (exec_ctx h).1

theorem exec_unknowns {i : Instr} {s s' : State} (h : exec i s = some s') : s'.unknowns = s.unknowns :=
  (exec_ctx h).2.1

theorem pushRegs_syms (t : State) (rs : List Reg) : (pushRegs t rs).syms = t.syms := by
  induction rs generalizing t with
  | nil => rfl
  | cons r rs ih => exact (ih _).trans rfl

theorem push_syms {i : Instr} {s s' : State} (h : push i s = some s') : s'.syms = s.syms := by
  cases i <;> simp only [push, reduceCtorEq] at h <;> split at h <;> cases h <;>
    first | rfl | exact pushRegs_syms _ _

theorem pop_syms {j : Instr} {s₁ s₂ s' : State} (h : pop j s₁ s₂ = some s') : s'.syms = s₂.syms := by
  have hp : ∀ (k : Nat) (r : Reg) (t : State), (popReg t r k).syms = t.syms := by
    intro k; induction k with
    | zero => intro r t; rfl
    | succ k ih => intro r t; exact (ih _ _).trans rfl
  cases j <;> simp only [pop, reduceCtorEq] at h <;> (repeat' split at h) <;> cases h <;>
    first | rfl | exact hp _ _ _

theorem execBlock_syms : ∀ {is : List Instr} {s s' : State} {t : List Leak},
    execBlock isa is s = some (s', t) → s'.syms = s.syms
  | [], _, _, _, h => by simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at h; rw [h.1]
  | i :: is, s, s', t, h => by
    simp only [execBlock] at h
    split at h
    · cases h
    · rename_i s₁ e
      obtain ⟨⟨s₂, t₂⟩, h₂, e₂⟩ := Option.map_eq_some_iff.mp h
      cases e₂
      exact (execBlock_syms h₂).trans (exec_syms e)

theorem Exec.syms {c : Prog isa} {s s' : State} {t : List Leak} (h : Exec isa c s t s') :
    s'.syms = s.syms := by
  induction h with
  | block e => exact execBlock_syms e
  | seq _ _ ih₁ ih₂ => exact ih₂.trans ih₁
  | iteT _ _ ih | iteF _ _ ih => exact ih
  | loopExit _ _ ih => exact ih
  | loopNext _ _ _ ih₁ ih₂ => exact ih₂.trans ih₁
  | call e₁ _ e₂ ih =>
    simp only [isa, call, Option.some.injEq] at e₁
    simp only [isa, ret] at e₂
    split at e₂ <;> [cases e₂; cases e₂]
    subst e₁; exact ih
  | frame e₁ _ e₂ ih => exact (pop_syms e₂).trans (ih.trans (push_syms e₁))
  | icall _ e₁ _ e₂ ih =>
    simp only [isa, call, Option.some.injEq] at e₁
    simp only [isa, ret] at e₂
    split at e₂ <;> [cases e₂; cases e₂]
    subst e₁; exact ih
  | icallNext _ _ _ ih => exact ih

/-- The state after `c` names the same addresses of statics as before it. -/
theorem WP.mono_syms {c : Prog isa} {s : State} {Q R : State → Prop} (h : WP isa c s Q)
    (k : ∀ s', Q s' → s'.syms = s.syms → R s') : WP isa c s R := by
  obtain ⟨t, s', he, hq⟩ := h
  exact ⟨t, s', he, k s' hq (Exec.syms he)⟩

/-- `Q` of the state after `c`, which may assume it names the same addresses
of statics as before. -/
theorem WP.of_syms {c : Prog isa} {s : State} {Q : State → Prop}
    (h : WP isa c s fun s' => s'.syms = s.syms → Q s') : WP isa c s Q :=
  WP.mono_syms h fun _ hq sy => hq sy

end VG.X86_64
