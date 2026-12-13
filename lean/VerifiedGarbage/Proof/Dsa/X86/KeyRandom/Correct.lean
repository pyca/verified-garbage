module

public import VerifiedGarbage.Impl.Dsa.X86.GenerateKey
public import VerifiedGarbage.Proof.Dsa.X86.KeyRandom.CTDefs
public import VerifiedGarbage.Proof.Dsa.X86.KeyRandom.CheckCall
public import VerifiedGarbage.Proof.Dsa.X86.KeyRandom.Finish
public import VerifiedGarbage.Proof.Dsa.X86.KeyRandom.InvokeTiming
public import VerifiedGarbage.Proof.Dsa.X86.KeyRandom.Result
public import VerifiedGarbage.Proof.Dsa.X86.KeyRandom.State
import VerifiedGarbage.Proof.Dsa.X86.KeyRandom.CallResult
import VerifiedGarbage.Proof.Dsa.X86.KeyRandom.Copy
import VerifiedGarbage.Proof.Dsa.X86.KeyRandom.DrawCT
import VerifiedGarbage.Proof.Dsa.X86.KeyRandom.Entry
import VerifiedGarbage.Proof.Dsa.X86.KeyRandom.GenerateCT
import VerifiedGarbage.Proof.Dsa.X86.RandomSignCorrect
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.X86.CallWith
import VerifiedGarbage.Proof.Mont.X86.Instr
public meta import VerifiedGarbage.Impl.Dsa.X86.KeyRandom
public meta import VerifiedGarbage.Proof.Framework.X86.RelCT

/-! # Cleanup branches on status and writes through public output pointers -/

@[expose] public section
namespace VG.Proof.Dsa.X86.KeyRandom
open VG VG.X86 VG.X86.Wp VG.Proof.Mont VG.Proof.Mont.X86 VG.Impl.Mont.X86
open VG.Impl.Dsa.X86 VG.Impl.Dsa.X86.KeyRandom VG.Impl.Dsa.X86.GenerateKey

def FinAt (p : Pub × Nat) : State → Prop := At (fun s₀ t => Fin s₀ t ∧ (rResult s₀).status = p.2) p.1

/-! ## The end -/

/-- Test the overall status. -/
theorem finTest_ok {s₀ t : State} (A : KeyABI s₀) (Fi : Fin s₀ t) :
    WP isa (.block [.mov .eax (.mem (sp oStatus)), .alu .cmp .eax (.imm 1)]) t fun u =>
      Ready s₀ u ∧ u.zf = some (decide ((rResult s₀).status = 1)) := by
  have hR := result_status_le A
  refine wp_movS (v := BitVec.ofNat 32 (rResult s₀).status)
    (by rw [Fi.ready.rf.readSlot (by decide)]; exact congrArg some Fi.status)
    fun t₁ u₁ _ => wp_cmpi fun t₂ f₂ _ z₂ => WP.block_nil ⟨(Fi.ready.upd u₁ (by decide)).fupd f₂, ?_⟩
  rw [z₂, u₁.gpr, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, sub_beq (by omega_using [hR]) (by decide)]

/-- The output's address and length. -/
theorem zeroHead_ok {s₀ t : State} (A : KeyABI s₀) (h : Ready s₀ t) :
    WP isa (.block [.mov .esi (.mem (KeyRandom.arg aOut)), .mov .ecx (.mem (KeyRandom.arg aOutLen)), .mov .eax (.imm 0)])
      t fun u => Ready s₀ u ∧ u.gpr .esi = X86.arg s₀ 0 ∧ u.gpr .ecx = X86.arg s₀ 1 := by
  refine wp_movS (h.argSrc A (j := 0) (by decide)) fun t₁ u₁ _ => ?_
  have h₁ := h.upd u₁ (by decide)
  refine wp_movS (h₁.argSrc A (j := 1) (by decide)) fun t₂ u₂ _ => wp_movS rfl fun t₃ u₃ _ => WP.block_nil ?_
  exact ⟨(h₁.upd u₂ (by decide)).upd u₃ (by decide), by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr],
    by rw [u₃.other _ (by decide), u₂.gpr]⟩

/-- The scalar cleared, and the address of `used`. -/
theorem finPrefix_ok {s₀ t : State} (A : KeyABI s₀) (h : Ready s₀ t) :
    WP isa (.block (clearNonce ++ ([.mov .edx (.mem (KeyRandom.arg aUsed))] : List Instr))) t fun u =>
      Ready s₀ u ∧ u.gpr .edx = X86.arg s₀ 2 := by
  refine clearNonce_ok h.rf fun t₁ _ m₁ k₁ _ => ?_
  have h₁ : Ready s₀ t₁ := h.congr k₁ (by rw [m₁]; exact clearMem_frame s₀ _ 8 (by decide))
  exact wp_movS (h₁.argSrc A (j := 2) (by decide)) fun t₂ u₂ _ => WP.block_nil ⟨h₁.upd u₂ (by decide), u₂.gpr⟩

/-- Ready, with public data `p.1`. -/
def ReadyAt (p : Pub × Nat) : State → Prop := At (fun s₀ t => Ready s₀ t) p.1

theorem zeroOut_ct : RelCT isa (Two fun p s => ReadyAt p s ∧ isa.eval .ne s = some true) zeroOut
    fun _ _ => True := by
  unfold zeroOut
  refine RelCT.seq (two_piece (Ψ := fun p => At (fun s₀ t => Ready s₀ t ∧ t.gpr .esi = X86.arg s₀ 0 ∧
      t.gpr .ecx = X86.arg s₀ 1) p.1) [.esp] (pins_at' (P := fun _ s₀ t => Ready s₀ t) Prod.fst
      fun _ _ _ h => h) (by taint_decide)
    fun p t ⟨⟨s₀, A, e, h⟩, _⟩ => WP.mono (zeroHead_ok A h) fun u hu => ⟨s₀, A, e, hu⟩) ?_
  refine two_taint [.esi, .ecx] (fun p t₁ t₂ h₁ h₂ r hr => ?_) (by taint_decide)
  obtain ⟨s₁, _, e₁, _, x₁, c₁⟩ := h₁
  obtain ⟨s₂, _, e₂, _, x₂, c₂⟩ := h₂
  have e := e₁.trans e₂.symm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · rw [x₁, x₂, pub_arg e 0 (by decide)]
  · rw [c₁, c₂, pub_arg e 1 (by decide)]

theorem finalBlock_ct : RelCT isa (Two ReadyAt)
    (.block (clearNonce ++ ([.mov .edx (.mem (KeyRandom.arg aUsed)), .mov .eax (.mem (sp oUsed)),
      .store (at_ .edx 0) .eax, .mov .eax (.imm 0), .store (at_ .edx 4) .eax,
      .mov .ebx (.mem (sp oSaveEbx)), .mov .esi (.mem (sp oSaveEsi)),
      .mov .edi (.mem (sp oSaveEdi)), .mov .ebp (.mem (sp oSaveEbp)),
      .mov .eax (.mem (sp oStatus))] : List Instr))) fun _ _ => True := by
  show RelCT isa _ (.block ((clearNonce ++ [.mov .edx (.mem (KeyRandom.arg aUsed))]) ++
    [.mov .eax (.mem (sp oUsed)), .store (at_ .edx 0) .eax, .mov .eax (.imm 0), .store (at_ .edx 4) .eax,
      .mov .ebx (.mem (sp oSaveEbx)), .mov .esi (.mem (sp oSaveEsi)),
      .mov .edi (.mem (sp oSaveEdi)), .mov .ebp (.mem (sp oSaveEbp)),
      .mov .eax (.mem (sp oStatus))])) _
  apply RelCT.block_append
  refine RelCT.seq (two_piece (Ψ := fun p => At (fun s₀ t => Ready s₀ t ∧ t.gpr .edx = X86.arg s₀ 2) p.1)
    [.esp] (pins_at (P := fun _ s₀ t => Ready s₀ t) Prod.fst fun _ _ _ h => h) (by taint_decide)
    fun p t ⟨s₀, A, e, h⟩ => WP.mono (finPrefix_ok A h) fun u hu => ⟨s₀, A, e, hu⟩) ?_
  refine two_taint [.esp, .edx] (fun p t₁ t₂ h₁ h₂ r hr => ?_) (by taint_decide)
  obtain ⟨s₁, _, e₁, r₁, d₁⟩ := h₁
  obtain ⟨s₂, _, e₂, r₂, d₂⟩ := h₂
  have e := e₁.trans e₂.symm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact esp_of_rf r₁.rf (pub_rBase e ▸ r₂.rf)
  · rw [d₁, d₂, pub_arg e 2 (by decide)]

theorem finish_ct : RelCT isa (Two FinAt) finish fun _ _ => True := by
  unfold finish
  refine RelCT.seq (two_piece (Ψ := fun (p : Pub × Nat) => At (fun s₀ t => Ready s₀ t ∧
      t.zf = some (decide (p.2 = 1))) p.1) [.esp]
    (pins_at (P := fun p s₀ t => Fin s₀ t ∧ (rResult s₀).status = p.2) Prod.fst fun _ _ _ h => h.1.ready)
    (by taint_decide) fun p t ⟨s₀, A, e, Fi, st⟩ => WP.mono (finTest_ok A Fi)
      fun u ⟨h, z⟩ => ⟨s₀, A, e, h, by rw [z, st]⟩) ?_
  refine RelCT.seq (R := Two ReadyAt) (two_ite (fun p t₁ t₂ ⟨_, _, _, _, z₁⟩ ⟨_, _, _, _, z₂⟩ => by
    simp only [eval, z₁, z₂]) ?_ ?_) finalBlock_ct
  · exact two_post (Ψ := ReadyAt) (two_map id (fun p t ⟨⟨s₀, A, e, h, _⟩, hb⟩ => ⟨⟨s₀, A, e, h⟩, hb⟩) zeroOut_ct)
      fun p t ⟨⟨s₀, A, e, h, _⟩, _⟩ => WP.mono (zeroOut_ok A h) fun u hu => ⟨s₀, A, e, hu.1⟩
  · exact two_post (Ψ := ReadyAt) (two_taint [] (fun _ _ _ _ _ _ h => by cases h) (by taint_decide))
      fun p t ⟨⟨s₀, A, e, h, _⟩, _⟩ => WP.block_nil ⟨s₀, A, e, h⟩

end VG.Proof.Dsa.X86.KeyRandom

end

/-! # The domain-checking branch and final cleanup have public control flow -/
@[expose] public section
namespace VG.Proof.Dsa.X86.KeyRandom
open VG VG.X86 VG.X86.Wp VG.Proof.Mont VG.Proof.Mont.X86 VG.Impl.Mont.X86
open VG.Impl.Dsa.X86 VG.Impl.Dsa.X86.KeyRandom VG.Impl.Dsa.X86.GenerateKey

structure CheckedState (I : State → Mem → Prop) (s t : State) : Prop where
  ready : Ready s t
  saved : Saved s t.mem
  used : slot t.mem (rBase s) oUsed = 0
  status : slot t.mem (rBase s) oStatus = 0
  zf : t.zf = some (!checked s)
  invariant : checked s = true → I s t.mem

theorem checkArgs_step {s t : State} (A : KeyABI s) (h : Ready s t) :
    WP isa (.block checkArgs) t fun u => Ready s u ∧ CheckCall.CallSlots s u := by
  change WP isa (.block (checkArgs ++ [])) t _
  refine CheckCall.checkArgs_ok A h fun u hu mu _ => WP.block_nil ⟨hu, ?_⟩
  intro i hi
  rw [mu]; exact CheckCall.argsMem_slots s _ _ i hi

theorem checked_step {I : State → Mem → Prop} (C : CheckInvoke I) {s₀ : State} (A : KeyABI s₀) :
    WP isa (.seq (.block (entry ++ checkArgs))
      (.seq C.code (.block [.alu .cmp .eax (.imm 0)])))
      (allocated KeyRandom.frameBytes s₀) (CheckedState I s₀) := by
  have h0 := alloc_ready A
  refine WP.seq (WP.block_append (WP.mono (entry_ok h0 (allocated_gpr _ _ (by decide))
    (allocated_gpr _ _ (by decide)) (allocated_gpr _ _ (by decide)) (allocated_gpr _ _ (by decide)))
    fun t ⟨ht, saved, used, status, _⟩ => ?_))
  change WP isa (.block (checkArgs ++ [])) t _
  refine CheckCall.checkArgs_ok A ht fun u hu mu ku => WP.block_nil ?_
  have ou := CheckCall.argsMem_outs s₀ t.mem
  rw [← mu] at ou
  have slots : CheckCall.CallSlots s₀ u := fun i hi => by rw [mu]; exact CheckCall.argsMem_slots s₀ _ _ i hi
  refine WP.seq (WP.mono (C.correct A hu slots) fun v ⟨hv, frame, _, eax, invariant⟩ => ?_)
  have low (d : Nat) (hd : 44 ≤ d) (hd' : d + 4 ≤ 120) :
      slot v.mem (rBase s₀) d = slot t.mem (rBase s₀) d := by
    rw [CheckCall.call_frame_slot A frame hd hd', outs_high ou (e := 44) (by decide) hd (by omega_using [hd'])]
  have savedV : Saved s₀ v.mem := saved.of_slots fun d hd hd' => low d hd (by omega_using [hd'])
  have usedV : slot v.mem (rBase s₀) oUsed = 0 := by rw [low _ (by decide) (by decide)]; exact used
  have statusV : slot v.mem (rBase s₀) oStatus = 0 := by rw [low _ (by decide) (by decide)]; exact status
  rw [checkResult_eq A hu] at eax invariant
  refine wp_cmpi fun w fw _ zw => WP.block_nil ?_
  have hw := hv.fupd fw
  have savedW : Saved s₀ w.mem := by rw [fw.mem]; exact savedV
  have usedW : slot w.mem (rBase s₀) oUsed = 0 := by rw [fw.mem]; exact usedV
  rw [eax] at zw
  refine ⟨hw, savedW, usedW, by rw [fw.mem]; exact statusV, ?_, by rw [fw.mem]; exact invariant⟩
  cases hc : checked s₀ <;> simp only [hc] at zw ⊢ <;> rw [zw] <;> rfl

theorem checked_branch {I : State → Mem → Prop} (D : DeriveInvoke I) (stable : StableScratch I) {s t : State} (A : KeyABI s) (h : CheckedState I s t) :
    WP isa (.ite .e (.block []) (generateWith D.code)) t (Fin s) := by
  cases hc : checked s with
  | true =>
    refine WP.ite false (by simp only [eval, h.zf, hc]; rfl) (fun e => Bool.noConfusion e) (fun _ => ?_)
    exact generateWith_ok D stable A h.ready hc h.saved h.used (h.invariant hc)
  | false =>
    refine WP.ite true (by simp only [eval, h.zf, hc]; rfl) (fun _ => WP.block_nil ?_) (fun e => Bool.noConfusion e)
    have R := result_eq A
    simp only [hc, Bool.false_eq_true, ite_false] at R
    exact ⟨h.ready, by rw [R]; exact h.used, by rw [R]; exact h.status,
      by rw [R]; intro e; contradiction, h.saved⟩

theorem bodyWith_ct {I : State → Mem → Prop} (C : CheckInvoke I) (D : DeriveInvoke I)
    (stable : StableScratch I) (ctC : CheckInvokeCT C) (ctD : DeriveInvokeCT D) {s₁ s₂ : State}
    (A₁ : KeyABI s₁) (A₂ : KeyABI s₂) (e : pubOf s₁ = pubOf s₂)
    (hk : keyLeak s₁ = keyLeak s₂) (hr : (rResult s₁).status = (rResult s₂).status)
    (ht : (rResult s₁).trace = (rResult s₂).trace)
    {tr₁ tr₂ : List Leak} {u₁ u₂ : State}
    (x₁ : Exec isa (bodyWith C.code D.code) (allocated KeyRandom.frameBytes s₁) tr₁ u₁)
    (x₂ : Exec isa (bodyWith C.code D.code) (allocated KeyRandom.frameBytes s₂) tr₂ u₂) :
    tr₁ = tr₂ := by
  have hkey : (rInput s₁).key = (rInput s₂).key :=
    (List.map_inj_right (fun _ _ h => BitVec.toNat_inj.1 h)).1 hk
  have hcheck := checked_eq e hkey
  unfold bodyWith at x₁ x₂
  cases x₁ with | seq en₁ re₁ => cases re₁ with | seq cl₁ re₁ => cases re₁ with | seq cm₁ re₁ => cases re₁ with | seq br₁ fi₁ =>
  cases x₂ with | seq en₂ re₂ => cases re₂ with | seq cl₂ re₂ => cases re₂ with | seq cm₂ re₂ => cases re₂ with | seq br₂ fi₂ =>
  have cen : RelCT isa (Two (At Ready)) (.block (entry ++ checkArgs)) (fun _ _ => True) :=
    two_taint [.esp] (pins_at id fun _ _ _ h => h) (by taint_decide)
  have een := (cen _ _ _ _ _ _ ⟨pubOf s₁, ⟨s₁, A₁, rfl, alloc_ready A₁⟩, s₂, A₂, e.symm, alloc_ready A₂⟩ en₁ en₂).1
  have entrySlots {s : State} (A : KeyABI s) :
      WP isa (.block (entry ++ checkArgs)) (allocated KeyRandom.frameBytes s)
        fun t => Ready s t ∧ CheckCall.CallSlots s t := by
    refine WP.block_append (WP.mono (entry_ok (alloc_ready A) (allocated_gpr _ _ (by decide))
      (allocated_gpr _ _ (by decide)) (allocated_gpr _ _ (by decide)) (allocated_gpr _ _ (by decide)))
      fun t ⟨h, _⟩ => checkArgs_step A h)
  obtain ⟨r₁, sl₁⟩ := post_of_exec (entrySlots A₁) en₁
  obtain ⟨r₂, sl₂⟩ := post_of_exec (entrySlots A₂) en₂
  have ecl := (ctC _ _ _ _ _ _ ⟨s₁, s₂, A₁, A₂, e, hk, r₁, r₂, sl₁, sl₂⟩ cl₁ cl₂).1
  have ccm : RelCT isa (fun _ _ => True) (.block [.alu .cmp .eax (.imm 0)]) (fun _ _ => True) :=
    RelCT.taint (A := taint) (τr []) (fun _ _ _ => agree_regs (by simp)) (by taint_decide)
  have ecm := (ccm _ _ _ _ _ _ trivial cm₁ cm₂).1
  have cs₁ := post_of_exec (checked_step C A₁) (.seq en₁ (.seq cl₁ cm₁))
  have cs₂ := post_of_exec (checked_step C A₂) (.seq en₂ (.seq cl₂ cm₂))
  have sameBranch : ∀ {a b : State}, CheckedState I s₁ a → CheckedState I s₂ b → eval .e a = eval .e b := by
    intro a b ha hb; simp only [eval, ha.zf, hb.zf, hcheck]
  have branchCT : ∀ {a b u v : State} {ta tb : List Leak}, CheckedState I s₁ a → CheckedState I s₂ b →
      Exec isa (.ite .e (.block []) (generateWith D.code)) a ta u →
      Exec isa (.ite .e (.block []) (generateWith D.code)) b tb v → ta = tb := by
    intro a b u v ta tb ha hb xa xb
    cases xa with
    | iteT fa xa =>
      cases xb with
      | iteF fb _ => have bad := fa.symm.trans ((sameBranch ha hb).trans fb); cases bad
      | iteT _ xb => cases xa with | block xa => cases xa; cases xb with | block xb => cases xb; rfl
    | iteF fa xa =>
      cases xb with
      | iteT fb _ => have bad := fa.symm.trans ((sameBranch ha hb).trans fb); cases bad
      | iteF fb xb =>
        have hc₁ : checked s₁ = true := by
          have ff : (!checked s₁) = false := by simpa only [eval, ha.zf, Option.some.injEq] using fa
          cases he : checked s₁ with
          | false => rw [he] at ff; contradiction
          | true => rfl
        have hc₂ : checked s₂ = true := hcheck ▸ hc₁
        exact congrArg (fun tr => Leak.branch false :: tr)
          (generateWith_ct D stable ctD A₁ A₂ e hk hc₁ hc₂ hr ht ha.ready hb.ready ha.used hb.used (ha.invariant hc₁) (hb.invariant hc₂) xa xb)
  have ebr := branchCT cs₁ cs₂ br₁ br₂
  have F₁ := post_of_exec (checked_branch D stable A₁ cs₁) br₁
  have F₂ := post_of_exec (checked_branch D stable A₂ cs₂) br₂
  have efi := (finish_ct _ _ _ _ _ _ ⟨(pubOf s₁, (rResult s₁).status),
    ⟨s₁, A₁, rfl, F₁, rfl⟩, s₂, A₂, e.symm, F₂, hr.symm⟩ fi₁ fi₂).1
  simp only [een, ecl, ecm, ebr, efi]
end VG.Proof.Dsa.X86.KeyRandom

end

/-! ### `Dsa.X86.KeyRandom.ConstantTime`, which the modules that import this one used -/

section

/-!
# The key generator is constant time (x86)

The contract's public data (the arguments, the public domain bytes, the status,
the consumption and the trace) gives two entries the same `BodyPub`, and the
frame's allocation leaks nothing.
-/

@[expose] public section

namespace VG.Proof.Dsa.X86.KeyRandom
open VG VG.X86 VG.X86.Wp VG.Proof.Mont VG.Proof.Mont.X86 VG.Impl.Mont.X86
open VG.Impl.Dsa.X86 VG.Impl.Dsa.X86.KeyRandom VG.Impl.Dsa.X86.GenerateKey

/-- Two entries with the same public data: the same arguments, q, public
key bytes, status and trace. -/
theorem random_public {s t : State} (H : (Spec.Dsa.generateKeyContract abi 232).pub s t) :
    pubOf s = pubOf t ∧ keyLeak s = keyLeak t ∧ (rResult s).status = (rResult t).status ∧
      (rResult s).trace = (rResult t).trace := by
  sig_pub [Spec.Dsa.generateKeyContract, Spec.Dsa.generateKeySig, abi, argSlots, argVal, argBytes] at H
  obtain ⟨hsp, hleak, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := H
  change keyLeak s ++ [(rResult s).status, (rResult s).used] ++ (rResult s).trace =
    keyLeak t ++ [(rResult t).status, (rResult t).used] ++ (rResult t).trace at hleak
  have hlen : (keyLeak s).length = (keyLeak t).length := by
    simp only [keyLeak, rInput, List.length_map, rBytes_length,
      a4]
  rw [List.append_assoc, List.append_assoc] at hleak
  obtain ⟨hk, hrest⟩ := List.append_inj hleak hlen
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hrest
  obtain ⟨hst, -, htr⟩ := hrest
  refine ⟨?_, hk, hst, htr⟩
  have hargs : ∀ i < 11, X86.arg s i = X86.arg t i := by
    intro i hi
    have c : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega_using [hi]
    rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]
  have hkey : (rInput s).key = (rInput t).key :=
    (List.map_inj_right (fun _ _ h => BitVec.toNat_inj.1 h)).1 hk
  have hp : (rInput s).pLen = (rInput t).pLen := congrArg BitVec.toNat a5
  have hq : (rInput s).qLen = (rInput t).qLen := congrArg BitVec.toNat a6
  simp only [pubOf, Pub.mk.injEq]
  refine ⟨hsp, List.map_congr_left fun i hi => hargs i (List.mem_range.mp hi), ?_⟩
  unfold rQBytes
  rw [hkey, hp, hq]

theorem alloc_push {s₀ : State} (A : KeyABI s₀) :
    isa.push (.alloc KeyRandom.frameBytes) s₀ = some (allocated KeyRandom.frameBytes s₀) := by
  have hsp : KeyRandom.frameBytes ≤ (s₀.gpr .esp).toNat := by have := A.stackLow; unfold KeyRandom.frameBytes; omega_using [this]
  have hn : 0 < KeyRandom.frameBytes ∧ KeyRandom.frameBytes < 4096 ∧ KeyRandom.frameBytes % 4 = 0 := by decide
  simp only [isa, push, hn.1, hn.2.1, hn.2.2, hsp, and_self, ite_true]
  rfl

/-- `vg_dsa_generate_key` leaks only what its contract makes public. -/
theorem generateKeyWith_constantTime {I : State → Mem → Prop} (C : CheckInvoke I) (D : DeriveInvoke I)
    (stable : StableScratch I) (ctC : CheckInvokeCT C) (ctD : DeriveInvokeCT D) :
    ConstantTime isa (Spec.Dsa.generateKeyContract abi 232).pre (Spec.Dsa.generateKeyContract abi 232).pub
      (codeWith C.code D.code) := by
  intro s t tsa tsb u w hs ht hpub ea eb
  have As := keyABI_of hs
  have At' := keyABI_of ht
  obtain ⟨e, hk, hst, htr⟩ := random_public hpub
  cases ea with
  | frame hap hab _ =>
    cases eb with
    | frame hbp hbb _ =>
      rw [alloc_push As, Option.some.injEq] at hap
      rw [alloc_push At', Option.some.injEq] at hbp
      subst hap hbp
      have hh := bodyWith_ct C D stable ctC ctD As At' e hk hst htr hab hbb
      simpa only [isa, addrs, List.map_nil, List.nil_append, List.append_nil] using hh

end VG.Proof.Dsa.X86.KeyRandom

end

end

/-!
# The key generator meets its contract (x86)

`code` reserves its frame and runs the body (`body_ok`): on return the
callee-saved registers and the return address are as on entry, and the
status, `out` and `used` are those of `Spec.Dsa.generateKeyBytes`.
-/

-- Formerly `VerifiedGarbage/Proof/Dsa/X86/KeyRandom/Body.lean`, which only this module imported.
section

/-! # The key-generation body checks before consuming randomness -/

section
namespace VG.Proof.Dsa.X86.KeyRandom
open VG VG.X86 VG.X86.Wp VG.Proof.Mont VG.Proof.Mont.X86 VG.Impl.Mont.X86
open VG.Impl.Dsa.X86 VG.Impl.Dsa.X86.KeyRandom VG.Impl.Dsa.X86.GenerateKey

theorem bodyWith_ok {I : State → Mem → Prop} (C : CheckInvoke I) (D : DeriveInvoke I) (stable : StableScratch I) {s₀ : State} (A : KeyABI s₀) :
    WP isa (bodyWith C.code D.code) (allocated KeyRandom.frameBytes s₀) (Finished s₀) := by
  have h0 := alloc_ready A
  unfold bodyWith
  refine WP.seq (WP.block_append (WP.mono (entry_ok h0 (allocated_gpr _ _ (by decide))
    (allocated_gpr _ _ (by decide)) (allocated_gpr _ _ (by decide)) (allocated_gpr _ _ (by decide)))
    fun t ⟨ht, saved, used, status, _⟩ => ?_))
  change WP isa (.block (checkArgs ++ [])) t _
  refine CheckCall.checkArgs_ok A ht fun u hu mu ku => WP.block_nil ?_
  have ou := CheckCall.argsMem_outs s₀ t.mem
  rw [← mu] at ou
  have slots : CheckCall.CallSlots s₀ u := fun i hi => by rw [mu]; exact CheckCall.argsMem_slots s₀ _ _ i hi
  refine WP.seq (WP.mono (C.correct A hu slots) fun v ⟨hv, frame, _, eax, invariant⟩ => ?_)
  have low (d : Nat) (hd : 44 ≤ d) (hd' : d + 4 ≤ 120) :
      slot v.mem (rBase s₀) d = slot t.mem (rBase s₀) d := by
    rw [CheckCall.call_frame_slot A frame hd hd', outs_high ou (e := 44) (by decide) hd (by omega)]
  have savedV : Saved s₀ v.mem := saved.of_slots fun d hd hd' => low d hd (by omega)
  have usedV : slot v.mem (rBase s₀) oUsed = 0 := by rw [low _ (by decide) (by decide)]; exact used
  have statusV : slot v.mem (rBase s₀) oStatus = 0 := by rw [low _ (by decide) (by decide)]; exact status
  rw [checkResult_eq A hu] at eax invariant
  refine WP.seq (wp_cmpi fun w fw _ zw => WP.block_nil ?_)
  have hw := hv.fupd fw
  have savedW : Saved s₀ w.mem := by rw [fw.mem]; exact savedV
  have usedW : slot w.mem (rBase s₀) oUsed = 0 := by rw [fw.mem]; exact usedV
  rw [eax] at zw
  by_cases valid : checked s₀ = true
  · simp only [valid, ite_true] at zw
    refine WP.seq (WP.ite false (by simp only [eval, zw]; rfl) (fun e => Bool.noConfusion e)
      (fun _ => WP.mono (generateWith_ok D stable A hw valid savedW usedW (by rw [fw.mem]; exact invariant valid)) fun sf F => ?_))
    exact finish_ok A F (result_status_le A) (result_key A)
  · simp only [valid] at zw
    refine WP.seq (WP.ite true (by simp only [eval, zw]; rfl) (fun _ => WP.block_nil ?_) (fun e => Bool.noConfusion e))
    have R := result_eq A
    simp only [valid] at R
    refine finish_ok A ⟨hw, ?_, ?_, ?_, savedW⟩ (result_status_le A) (result_key A)
    · rw [R]; exact usedW
    · rw [R, fw.mem]; exact statusV
    · rw [R]; intro e; contradiction

end VG.Proof.Dsa.X86.KeyRandom
end

end

@[expose] public section

namespace VG.Proof.Dsa.X86.KeyRandom
open VG VG.X86 VG.X86.Wp VG.Proof.Mont VG.Proof.Mont.X86 VG.Impl.Mont.X86
open VG.Impl.Dsa.X86 VG.Impl.Dsa.X86.KeyRandom VG.Impl.Dsa.X86.GenerateKey

theorem bodyWith_noSp (check derive : Prog isa) (C : NoSp check) (D : NoSp derive) : NoSp (bodyWith check derive) := by
  unfold bodyWith generateWith sampledWith
  exact .seq' (.of_all (by decide +kernel)) (.seq' C
    (.seq' (.of_all (by decide +kernel)) (.seq'
      (.ite' (.of_all (by decide +kernel))
        (.seq' (.of_all (by decide +kernel)) (.seq' (.of_all (by decide +kernel))
          (.ite' (.of_all (by decide +kernel))
            (.seq' (.of_all (by decide +kernel)) (.seq' (.of_all (by decide +kernel))
              (.ite' (.seq' (.of_all (by decide +kernel)) (.seq' D (.of_all (by decide +kernel))))
                (.of_all (by decide +kernel)))))))))
      (.of_all (by decide +kernel)))))

/-- What the body leaves holds whatever the stack's bytes are and the unknowns. -/
theorem Finished.release {s₀ u : State} (A : KeyABI s₀) (hF : Finished s₀ u) {m : Mem}
    (fl : Frame [rStack s₀] u.mem m) (uu : Nat → BitVec 32) :
    Finished s₀ { u with mem := m, unknowns := uu } := by
  have hb := A.outBound
  have hu := A.usedBound
  obtain slot_eq : ∀ d, d + 4 ≤ 8 →
      slot m (argumentPointer s₀ 2) d = slot u.mem (argumentPointer s₀ 2) d := fun d hd =>
    fl.readW (r := ⟨off (argumentPointer s₀ 2) d, 4⟩)
      (by have := Offset.contains_base (off (argumentPointer s₀ 2) d) (d := 0) (n := 4) (k := 4) (by decide)
            (by decide)
          rwa [BitVec.add_zero] at this)
      (fun r hr => by
        rw [List.mem_singleton.mp hr]
        exact (A.stackUsedWide.sub_right (Offset.sub_base _ hd)).symm) (by decide)
  refine ⟨hF.ready.congr (rs := []) ⟨fun _ _ => rfl, rfl, rfl⟩ fl, hF.eax, hF.ebx, hF.esi, hF.edi, hF.ebp,
    ?_, ?_, ?_⟩
  · rw [← hF.out]
    exact VG.Proof.Dsa.X86.rBytes_frame fl (fun r hr => by rw [List.mem_singleton.mp hr]; exact A.stackOutWide.symm)
      (by omega_using [])
  · rw [← hF.usedLo]; exact slot_eq 0 (by decide)
  · rw [← hF.usedHi]; exact slot_eq 4 (by decide)

theorem codeWith_ok {I : State → Mem → Prop} (C : CheckInvoke I) (D : DeriveInvoke I)
    (stable : StableScratch I) (nc : NoSp C.code) (nd : NoSp D.code) {s₀ : State} (A : KeyABI s₀) :
    WP isa (codeWith C.code D.code) s₀ fun s' => ∃ u, Finished s₀ u ∧ s' = freed KeyRandom.frameBytes u := by
  obtain hsub : Region.Sub (below (s₀.gpr .esp) KeyRandom.frameBytes) (rStack s₀) := by
    show Region.Sub ⟨(s₀.gpr .esp - BitVec.ofNat 32 KeyRandom.frameBytes).setWidth 64, KeyRandom.frameBytes⟩ _
    rw [alloc_base A, rBase, rLow_off]; exact Offset.sub_base _ (by decide)
  exact WP.alloc ⟨by decide, by decide, by decide⟩ (by have := A.stackLow; unfold KeyRandom.frameBytes; omega_using [this])
    (bodyWith_noSp C.code D.code nc nd) (bodyWith_ok C D stable A) fun u m uu hu fl =>
      ⟨_, hu.release A (fl.sub fun r hr => ⟨rStack s₀, List.mem_singleton_self _, by
        rw [List.mem_singleton.mp hr]; exact hsub⟩) uu, rfl⟩

theorem freed_esp_eq {s₀ u : State} (A : KeyABI s₀) (h : Ready s₀ u) :
    (freed KeyRandom.frameBytes u).gpr .esp = s₀.gpr .esp := by
  rw [freed_esp]
  have h1 := h.rf.esp
  rw [← alloc_base A] at h1
  have e : u.gpr .esp = s₀.gpr .esp - BitVec.ofNat 32 KeyRandom.frameBytes := by
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat h1
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) (by decide : 2 ^ 32 ≤ 2 ^ 64)),
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) (by decide : 2 ^ 32 ≤ 2 ^ 64))] at this
    exact this
  rw [e, BitVec.sub_add_cancel]

/-- `vg_dsa_generate_key` meets its contract. -/
theorem generateKeyWith_correct {I : State → Mem → Prop} (C : CheckInvoke I) (D : DeriveInvoke I)
    (stable : StableScratch I) (nc : NoSp C.code) (nd : NoSp D.code) (s : State) (hpre : (Spec.Dsa.generateKeyContract abi 232).pre s) :
    ∃ t s', Exec isa (codeWith C.code D.code) s t s' ∧ abiPreserved s s' ∧
      (Spec.Dsa.generateKeyContract abi 232).post s s' := by
  have A := keyABI_of hpre
  obtain ⟨t, s', he, u, hF, rfl⟩ := codeWith_ok C D stable nc nd A
  refine ⟨t, _, he, ⟨fun r hr => ?_, ?_⟩, ?_⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · rw [freed_gpr _ _ (by decide)]; exact hF.ebx
    · rw [freed_gpr _ _ (by decide)]; exact hF.esi
    · rw [freed_gpr _ _ (by decide)]; exact hF.edi
    · rw [freed_gpr _ _ (by decide)]; exact hF.ebp
    · exact freed_esp_eq A hF.ready
  · show u.mem.readW _ 32 = _
    have hs := A.stackLow
    refine hF.ready.frame.readW (r := ⟨(s.gpr .esp).setWidth 64, 4⟩)
      (by have := Offset.contains_base ((s.gpr .esp).setWidth 64) (d := 0) (n := 4) (k := 4) (by decide)
            (by decide)
          rwa [BitVec.add_zero] at this) (fun r hr => ?_) (by decide)
    simp only [rWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact Offset.base_disjoint_below _ (by decide)
    · exact A.retOut
    · exact A.retScratch
    · exact A.retUsed
  · sig_post [Spec.Dsa.generateKeyContract, Spec.Dsa.generateKeySig, abi, argSlots, argVal, argBytes, stackBelow]
    have hle := result_status_le A
    have hul : (rResult s).used < 2 ^ 32 := by
      have := result_used_le A
      have : (rInput s).rand.length < 2 ^ 32 := by simp only [rInput, rBytes_length]; exact BitVec.isLt _
      omega_arith
    refine ⟨?_, hF.out, ?_⟩
    · rw [BitVec.setWidth_append_eq_right]
      show (u.gpr .eax).toNat = (rResult s).status
      rw [hF.eax, toNat_ofNat_lt (by omega_using [hle])]
    · show Spec.Rsa.wordsAt u.mem (argumentPointer s 2) 1 = [BitVec.ofNat 64 (rResult s).used]
      simp only [Spec.Rsa.wordsAt, List.range_one, List.map_cons, List.map_nil, Nat.mul_zero]
      refine congrArg (· :: []) (BitVec.eq_of_toNat_eq ?_)
      have := word_eq_w32 u.mem (argumentPointer s 2) 0
      simp only [Mont.word, w32, off] at this
      show (u.mem.readW (argumentPointer s 2 + BitVec.ofNat 64 0) 64).toNat = _
      rw [this, show (0 + 4 : Nat) = 4 from rfl]
      have lo : (u.mem.readW (argumentPointer s 2 + BitVec.ofNat 64 0) 32) = _ := hF.usedLo
      have hi : (u.mem.readW (argumentPointer s 2 + BitVec.ofNat 64 4) 32) = _ := hF.usedHi
      rw [lo, hi, toNat_ofNat_lt hul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hul])]
      rfl

end VG.Proof.Dsa.X86.KeyRandom
