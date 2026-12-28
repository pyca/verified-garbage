module
-- separate module: its facts about the code build in parallel with the proofs of `CT`, which `Table` also imports

public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86.Curve

/-!
# Deterministic ECDSA on x86 (32-bit): no instruction writes `esp`

As on x86-64 (`Proof/Ecdsa/Rfc6979/X86_64/Table.lean`): for code `c`
(`Impl.Ecdsa.Rfc6979.X86.Cfg`) whose blocks of the curve write no `esp`
(`RfcT`, which each curve's file checks), whose table's functions write
none (`FnsOk`) and whose `core` writes none: the frame's body (`body_okP`),
and so the whole function.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Rfc6979.X86

open VG VG.X86 VG.Impl.Ecdsa.Rfc6979.X86

/-- No instruction of `x` writes `esp`. -/
abbrev OkP (x : Prog isa) : Prop := x.allInstrs (fun i => !Taint.clobbers i .esp) = true

theorem okP_seq {a b : Prog isa} (ha : OkP a) (hb : OkP b) : OkP (.seq a b) := by
  show (a.allInstrs _ && b.allInstrs _) = true; rw [ha, hb]; rfl

theorem okP_ite {cnd : Cond} {a b : Prog isa} (ha : OkP a) (hb : OkP b) : OkP (.ite cnd a b) := by
  show (a.allInstrs _ && b.allInstrs _) = true; rw [ha, hb]; rfl

theorem okP_loop {cnd : Cond} {a : Prog isa} (ha : OkP a) : OkP (.loop a cnd) := ha

theorem okP_call {n : String} {a : Prog isa} (ha : OkP a) : OkP (.call n a) := ha

theorem okP_push {rs : List Reg} {n : Nat} {a : Prog isa} (ha : OkP a) : OkP (.frame (.push rs) a (.pop .ecx n)) := by
  show ((!Taint.clobbers (.push rs) .esp) && a.allInstrs _ && !Taint.clobbers (.pop .ecx n) .esp) = true
  rw [ha]; rfl

/-- No instruction of any of the functions `ts` writes `esp`. -/
def FnsOk (ts : List (String × Prog isa)) : Prop := ∀ q ∈ ts, OkP q.2

theorem icalls_okP : ∀ {ts : List (String × Prog isa)}, FnsOk ts → OkP (Code.icalls (.callr .eax) ts)
  | [], _ => rfl
  | q :: ts, h => by
    have hq := h q (List.mem_cons_self ..)
    have ih := icalls_okP (ts := ts) fun r hr => h r (List.mem_cons_of_mem _ hr)
    show (Code.icalls (.callr .eax) (q :: ts)).allInstrs _ = true
    simp only [Code.icalls, Code.allInstrs, show q.2.allInstrs _ = true from hq,
      show (Code.icalls (.callr .eax) ts).allInstrs _ = true from ih, Bool.and_true]; rfl

theorem tcall_okP {j : Nat} {ts : List (String × Prog isa)} {rs : List Reg} (h : FnsOk ts) :
    OkP (Cfg.tcall j ts rs) := by
  show ((!Taint.clobbers (.push rs) .esp) && (true && (true && (Code.icalls (.callr .eax) ts).allInstrs _)) &&
    !Taint.clobbers (.pop .eax rs.length) .esp) = true
  rw [icalls_okP h]; rfl

/-- The code's blocks of the curve, with the functions it calls and the
bound on candidates of `cfgC`'s, which each curve's `RfcT` is of. -/
abbrev strip (c : Cfg) : Cfg := { c with f := ⟨[], [], []⟩, tries := 8, coreN := "", coreC := .block [] }

theorem cpLoop_okP : OkP Cfg.cpLoop := rfl
theorem save_okP : OkP Cfg.save := rfl
theorem restore_okP : OkP Cfg.restore := rfl

section Esp

variable {c : Cfg} (hT : RfcT (strip c)) (hf : FnsOk c.f.init ∧ FnsOk c.f.upd ∧ FnsOk c.f.fin)
include hf

theorem initK_okP : OkP c.initK := okP_seq rfl (tcall_okP hf.1)

theorem updV_okP : OkP c.updV := okP_seq rfl (tcall_okP hf.2.1)

theorem fin_okP (len dst : Nat) (h : OkB (Cfg.finArgs len dst)) : OkP (c.fin len dst) :=
  okP_seq h (tcall_okP hf.2.2)

theorem hmacVS_okP : OkP c.hmacVS :=
  okP_seq (initK_okP hf) (okP_seq save_okP (okP_seq (updV_okP hf) (fin_okP hf _ _ rfl)))

theorem hmacVR_okP : OkP c.hmacVR := okP_seq restore_okP (okP_seq (updV_okP hf) (fin_okP hf _ _ rfl))

theorem hmacK_okP (fresh : Bool) (len : Nat) (hu : OkB (Cfg.updMArgs len)) (hn : OkB (Cfg.finArgs len fK)) :
    OkP (c.hmacK fresh len) := by
  unfold Cfg.hmacK
  refine okP_seq ?_ (okP_seq (updV_okP hf) (okP_seq (okP_seq hu (tcall_okP hf.2.1)) (fin_okP hf _ _ hn)))
  cases fresh
  · exact (by exact restore_okP : OkP Cfg.restore)
  · exact initK_okP hf

include hT

theorem rekeyFull_okP (b : Nat) (hb : b < 2) : OkP (c.rekeyFull b) := by
  unfold Cfg.rekeyFull
  obtain rfl | rfl : b = 0 ∨ b = 1 := by omega_using [hb]
  · exact okP_seq rfl (okP_seq (by exact hT.iMsgF₀) (okP_seq (hmacK_okP hf _ _ (by exact hT.iUpdM)
      (by exact hT.iFinM)) (hmacVS_okP hf)))
  · exact okP_seq rfl (okP_seq (by exact hT.iMsgF₁) (okP_seq (hmacK_okP hf _ _ (by exact hT.iUpdM)
      (by exact hT.iFinM)) (hmacVS_okP hf)))

theorem rekey_okP : OkP c.rekey :=
  okP_seq rfl (okP_seq (by exact hT.iMsgN) (okP_seq (hmacK_okP hf _ _ rfl rfl) (hmacVS_okP hf)))

omit hf in
theorem candTop_okP : OkP c.candTop := by
  unfold Cfg.candTop
  split
  · exact okP_seq rfl (by exact hT.iConvT)
  · rfl

theorem cand_okP : OkP c.cand :=
  okP_seq rfl (okP_seq (okP_loop (okP_seq (hmacVR_okP hf) (okP_seq rfl (okP_seq cpLoop_okP (by exact hT.iTStep)))))
    (candTop_okP hT))

theorem tryOne_okP (hcore : OkP c.coreC) : OkP c.tryOne :=
  okP_seq (cand_okP hT hf) (okP_seq (by exact hT.iCoreArgs) (okP_seq (okP_push (okP_call hcore)) (okP_seq rfl
    (okP_ite (okP_seq (rekey_okP hT hf) rfl) rfl))))

omit hf in
theorem prepH_okP : OkP c.prepH := by
  unfold Cfg.prepH
  split
  · exact okP_seq (by exact hT.iXcArgs) (okP_seq cpLoop_okP (okP_seq rfl (by exact hT.iConvC)))
  · exact by exact hT.iReduce

/-- The frame's body: no instruction writes `esp`. -/
theorem body_okP (hcore : OkP c.coreC) : OkP c.body :=
  okP_seq rfl (okP_seq rfl (okP_seq (okP_seq (by exact hT.iXArgs) cpLoop_okP) (okP_seq (prepH_okP hT) (okP_seq rfl
    (okP_seq (rekeyFull_okP hT hf 0 (by decide)) (okP_seq (rekeyFull_okP hT hf 1 (by decide)) (okP_seq rfl
      (okP_seq (okP_loop (tryOne_okP hT hf hcore)) rfl))))))))

end Esp

/-! ## No instruction writes `ebp` -/

section Ebp

/-- No instruction of `x` writes `ebp`. -/
abbrev FpP (x : Prog isa) : Prop := x.allInstrs (fun i => !Taint.clobbers i .ebp) = true

private theorem allInstrs_of_all {p : Instr → Bool} {c : Prog isa} (h : c.all p = true) : c.allInstrs p = true := by
  induction c with
  | block is => induction is <;> simp_all [Code.all, Code.allInstrs]
  | _ => simp_all [Code.all, Code.allInstrs]

theorem fpP_of_noFp {c : Prog isa} (h : noFp c = true) : FpP c := allInstrs_of_all h

theorem fpP_seq {a b : Prog isa} (ha : FpP a) (hb : FpP b) : FpP (.seq a b) := by
  show (a.allInstrs _ && b.allInstrs _) = true; rw [ha, hb]; rfl

theorem fpP_ite {cnd : Cond} {a b : Prog isa} (ha : FpP a) (hb : FpP b) : FpP (.ite cnd a b) := by
  show (a.allInstrs _ && b.allInstrs _) = true; rw [ha, hb]; rfl

theorem fpP_loop {cnd : Cond} {a : Prog isa} (ha : FpP a) : FpP (.loop a cnd) := ha

theorem fpP_call {n : String} {a : Prog isa} (ha : FpP a) : FpP (.call n a) := ha

theorem fpP_push {rs : List Reg} {n : Nat} {a : Prog isa} (ha : FpP a) : FpP (.frame (.push rs) a (.pop .ecx n)) := by
  show ((!Taint.clobbers (.push rs) .ebp) && a.allInstrs _ && !Taint.clobbers (.pop .ecx n) .ebp) = true
  rw [ha]; rfl

/-- No instruction of any of the functions `ts` writes `ebp`. -/
def FnsFp (ts : List (String × Prog isa)) : Prop := ∀ q ∈ ts, FpP q.2

theorem icalls_fpP : ∀ {ts : List (String × Prog isa)}, FnsFp ts → FpP (Code.icalls (.callr .eax) ts)
  | [], _ => rfl
  | q :: ts, h => by
    have hq := h q (List.mem_cons_self ..)
    have ih := icalls_fpP (ts := ts) fun r hr => h r (List.mem_cons_of_mem _ hr)
    show (Code.icalls (.callr .eax) (q :: ts)).allInstrs _ = true
    simp only [Code.icalls, Code.allInstrs, show q.2.allInstrs _ = true from hq,
      show (Code.icalls (.callr .eax) ts).allInstrs _ = true from ih, Bool.and_true]; rfl

theorem tcall_fpP {j : Nat} {ts : List (String × Prog isa)} {rs : List Reg} (h : FnsFp ts) :
    FpP (Cfg.tcall j ts rs) := by
  show ((!Taint.clobbers (.push rs) .ebp) && (true && (true && (Code.icalls (.callr .eax) ts).allInstrs _)) &&
    !Taint.clobbers (.pop .eax rs.length) .ebp) = true
  rw [icalls_fpP h]; rfl

theorem cpLoop_fpP : FpP Cfg.cpLoop := rfl
theorem save_fpP : FpP Cfg.save := rfl
theorem restore_fpP : FpP Cfg.restore := rfl

variable {c : Cfg} (hT : RfcT (strip c)) (hf : FnsFp c.f.init ∧ FnsFp c.f.upd ∧ FnsFp c.f.fin)
include hf

theorem initK_fpP : FpP c.initK := fpP_seq rfl (tcall_fpP hf.1)

theorem updV_fpP : FpP c.updV := fpP_seq rfl (tcall_fpP hf.2.1)

theorem fin_fpP (len dst : Nat) (h : FpB (Cfg.finArgs len dst)) : FpP (c.fin len dst) :=
  fpP_seq h (tcall_fpP hf.2.2)

theorem hmacVS_fpP : FpP c.hmacVS :=
  fpP_seq (initK_fpP hf) (fpP_seq save_fpP (fpP_seq (updV_fpP hf) (fin_fpP hf _ _ rfl)))

theorem hmacVR_fpP : FpP c.hmacVR := fpP_seq restore_fpP (fpP_seq (updV_fpP hf) (fin_fpP hf _ _ rfl))

theorem hmacK_fpP (fresh : Bool) (len : Nat) (hu : FpB (Cfg.updMArgs len)) (hn : FpB (Cfg.finArgs len fK)) :
    FpP (c.hmacK fresh len) := by
  unfold Cfg.hmacK
  refine fpP_seq ?_ (fpP_seq (updV_fpP hf) (fpP_seq (fpP_seq hu (tcall_fpP hf.2.1)) (fin_fpP hf _ _ hn)))
  cases fresh
  · exact (by exact restore_fpP : FpP Cfg.restore)
  · exact initK_fpP hf

include hT

theorem rekeyFull_fpP (b : Nat) (hb : b < 2) : FpP (c.rekeyFull b) := by
  unfold Cfg.rekeyFull
  obtain rfl | rfl : b = 0 ∨ b = 1 := by omega_using [hb]
  · exact fpP_seq rfl (fpP_seq (by exact hT.fMsgF₀) (fpP_seq (hmacK_fpP hf _ _ (by exact hT.fUpdM)
      (by exact hT.fFinM)) (hmacVS_fpP hf)))
  · exact fpP_seq rfl (fpP_seq (by exact hT.fMsgF₁) (fpP_seq (hmacK_fpP hf _ _ (by exact hT.fUpdM)
      (by exact hT.fFinM)) (hmacVS_fpP hf)))

theorem rekey_fpP : FpP c.rekey :=
  fpP_seq rfl (fpP_seq (by exact hT.fMsgN) (fpP_seq (hmacK_fpP hf _ _ rfl rfl) (hmacVS_fpP hf)))

omit hf in
theorem candTop_fpP : FpP c.candTop := by
  unfold Cfg.candTop
  split
  · exact fpP_seq rfl (by exact hT.fConvT)
  · rfl

theorem cand_fpP : FpP c.cand :=
  fpP_seq rfl (fpP_seq (fpP_loop (fpP_seq (hmacVR_fpP hf) (fpP_seq rfl (fpP_seq cpLoop_fpP (by exact hT.fTStep)))))
    (candTop_fpP hT))

theorem tryOne_fpP (hcore : FpP c.coreC) : FpP c.tryOne :=
  fpP_seq (cand_fpP hT hf) (fpP_seq (by exact hT.fCoreArgs) (fpP_seq (fpP_push (fpP_call hcore)) (fpP_seq rfl
    (fpP_ite (fpP_seq (rekey_fpP hT hf) rfl) rfl))))

omit hf in
theorem prepH_fpP : FpP c.prepH := by
  unfold Cfg.prepH
  split
  · exact fpP_seq (by exact hT.fXcArgs) (fpP_seq cpLoop_fpP (fpP_seq rfl (by exact hT.fConvC)))
  · exact by exact hT.fReduce

/-- The frame's body: no instruction writes `ebp`. -/
theorem body_fpP (hcore : FpP c.coreC) : FpP c.body :=
  fpP_seq rfl (fpP_seq rfl (fpP_seq (fpP_seq (by exact hT.fXArgs) cpLoop_fpP) (fpP_seq (prepH_fpP hT) (fpP_seq rfl
    (fpP_seq (rekeyFull_fpP hT hf 0 (by decide)) (fpP_seq (rekeyFull_fpP hT hf 1 (by decide)) (fpP_seq rfl
      (fpP_seq (fpP_loop (tryOne_fpP hT hf hcore)) rfl))))))))

end Ebp

end VG.Proof.Ecdsa.Rfc6979.X86
