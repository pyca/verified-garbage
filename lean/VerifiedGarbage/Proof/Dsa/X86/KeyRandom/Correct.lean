module

public import VerifiedGarbage.Impl.Dsa.X86.GenerateKey
public import VerifiedGarbage.Proof.Dsa.X86.KeyRandom.CTDefs
public import VerifiedGarbage.Proof.Dsa.X86.KeyRandom.CheckCall
public import VerifiedGarbage.Proof.Dsa.X86.KeyRandom.Finish
public import VerifiedGarbage.Proof.Dsa.X86.KeyRandom.InvokeTiming
public import VerifiedGarbage.Proof.Dsa.X86.KeyRandom.Result
public import VerifiedGarbage.Proof.Dsa.X86.KeyRandom.State
public import VerifiedGarbage.Proof.Mont.Words32
public import VerifiedGarbage.Proof.Framework.X86.KeepFp
import VerifiedGarbage.Proof.Dsa.RandomTraceResult
import VerifiedGarbage.Proof.Dsa.X86.KeyRandom.Copy
import VerifiedGarbage.Proof.Dsa.X86.KeyRandom.Entry
import VerifiedGarbage.Proof.Dsa.X86.KeyRandom.SampleCT
import VerifiedGarbage.Proof.Dsa.X86.RandomAttempt
import VerifiedGarbage.Proof.Dsa.X86.RandomSignCorrect
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.X86.CallWith
import VerifiedGarbage.Proof.Mont.X86.Instr
public meta import VerifiedGarbage.Impl.Dsa.X86.GenerateKey
public meta import VerifiedGarbage.Impl.Dsa.X86.KeyRandom
public meta import VerifiedGarbage.Proof.Framework.X86.RelCT

/-! # The domain and sampling decisions disclosed by the key-generation contract -/
@[expose] public section
namespace VG.Proof.Dsa.X86.KeyRandom
open VG VG.X86

theorem sample_trace_le (q fuel : Nat) (rand : List Byte) :
    ∀ x ∈ (Spec.Dsa.Random.sample q fuel rand).trace, x ≤ 4 := by
  induction fuel generalizing rand with
  | zero => simp [Spec.Dsa.Random.sample]
  | succ fuel ih =>
    rw [Spec.Dsa.Random.sample]
    split
    · simp
    · dsimp only
      split
      · simp
      · split
        · simp
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · decide
          · exact ih _ x hx

theorem draw_trace {s : State} (A : KeyABI s) (hc : checked s = true) :
    (rResult s).trace.filter (fun x => decide (x ≤ 4)) = (draw s).trace := by
  have hle := sample_trace_le (Spec.Dsa.decodeBE (rQBytes s)) 128 (rInput s).rand
  rw [result_eq A, hc]
  simp only [ite_true]
  cases (draw s).scalar with
  | none => exact List.filter_eq_self.mpr fun x hx => decide_eq_true (hle x hx)
  | some k =>
    dsimp only
    rw [List.filter_append, List.filter_eq_self.mpr fun x hx => decide_eq_true (hle x hx)]
    split <;> exact List.append_nil _

theorem checked_eq {s t : State} (e : pubOf s = pubOf t) (hk : (rInput s).key = (rInput t).key) :
    checked s = checked t := by
  unfold checked Spec.Dsa.checkParametersBytes
  rw [hk]
  have hp := congrArg BitVec.toNat (pub_arg e 5 (by decide))
  have hq := congrArg BitVec.toNat (pub_arg e 6 (by decide))
  change (rInput s).pLen = (rInput t).pLen at hp
  change (rInput s).qLen = (rInput t).qLen at hq
  rw [hp, hq]

theorem sample_status_eq {s t : State} (e : pubOf s = pubOf t)
    (htr : (draw s).trace = (draw t).trace) :
    VG.Proof.Dsa.Random.sampleStatus (draw s) = VG.Proof.Dsa.Random.sampleStatus (draw t) := by
  unfold draw at htr ⊢
  rw [pub_qBytes e] at htr ⊢
  exact (VG.Proof.Dsa.Random.sample_trace_agree htr).2.2

end VG.Proof.Dsa.X86.KeyRandom

end

/-! # The accepted draw calls derivation with only its permitted leak -/
@[expose] public section
namespace VG.Proof.Dsa.X86.KeyRandom
open VG VG.X86 VG.X86.Wp VG.Proof.Mont VG.Proof.Mont.X86 VG.Impl.Mont.X86
open VG.Impl.Dsa.X86 VG.Impl.Dsa.X86.KeyRandom VG.Impl.Dsa.X86.GenerateKey

theorem post_of_exec {c : Prog isa} {s t : State} {tr : List Leak} {Q : State → Prop}
    (h : WP isa c s Q) (e : Exec isa c s tr t) : Q t := by
  obtain ⟨_, u, he, hq⟩ := h
  obtain ⟨_, rfl⟩ := Exec.det e he
  exact hq

theorem deriveArgs_step {s t : State} (A : KeyABI s) (h : Ready s t) {k : Nat}
    (hn : Spec.Rsa.bytesAt t.mem (off (rBase s) oNonce) (rQBytes s).length =
      Spec.Dsa.encodeBE (rQBytes s).length k) :
    WP isa (.block deriveArgs) t fun u => Ready s u ∧ CallSlots s u ∧
      callResult s u = Spec.Dsa.deriveKeyBytes (rInput s).pLen (rInput s).qLen (rInput s).key
        (Spec.Dsa.encodeBE (rInput s).qLen k) ∧ Outs (rBase s) [(0,36)] t.mem u.mem := by
  have hql := rQBytes_le A
  change WP isa (.block (deriveArgs ++ [])) t _
  refine deriveArgs_ok A h fun u hu mu ku => WP.block_nil ⟨hu, ?_, ?_, ?_⟩
  · intro i hi
    rw [mu, ku.1 .esp (by decide)]
    exact argsMem_slots s _ _ i hi
  · apply callResult_eq A hu
    have ou := argsMem_outs s t.mem (t.gpr .esp)
    rw [← mu] at ou
    rw [outs_frame_bytes ou (by decide) (by unfold oNonce; omega_using [hql])]
    exact hn
  · have ou := argsMem_outs s t.mem (t.gpr .esp)
    rw [←mu] at ou
    exact ou

theorem sampleCmp {s t : State} (A : KeyABI s) (O : SampleOut s 0 (draw s) t)
    (ax : t.gpr .eax = BitVec.ofNat 32 (VG.Proof.Dsa.Random.sampleStatus (draw s))) :
    WP isa (.block [.alu .cmp .eax (.imm 1)]) t fun u =>
      SampleOut s 0 (draw s) u ∧
      u.zf = some (decide (VG.Proof.Dsa.Random.sampleStatus (draw s) = 1)) := by
  have h := O.smp.choose_spec.ready
  have hl := sampleStatus_le (draw s)
  refine wp_cmpi fun u fu _ zu => WP.block_nil ⟨O.mem A (h.fupd fu) fu.mem, ?_⟩
  rw [zu, ax, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, sub_beq (by omega_using [hl]) (by decide)]

theorem scalar_of_status {S : Spec.Dsa.Random.Sample} (h : VG.Proof.Dsa.Random.sampleStatus S = 1) :
    ∃ k, S.scalar = some k := by
  cases hx : S.scalar with
  | some k => exact ⟨k, rfl⟩
  | none => simp only [VG.Proof.Dsa.Random.sampleStatus, hx] at h; split at h <;> contradiction

theorem sampledWith_ct {I : State → Mem → Prop} (F : DeriveInvoke I) (stable : StableScratch I)
    (timing : DeriveInvokeCT F) {s₁ s₂ t₁ t₂ : State}
    (A₁ : KeyABI s₁) (A₂ : KeyABI s₂) (e : pubOf s₁ = pubOf s₂)
    (hk : keyLeak s₁ = keyLeak s₂) (hc₁ : checked s₁ = true) (hc₂ : checked s₂ = true)
    (hr : (rResult s₁).status = (rResult s₂).status)
    (hs : VG.Proof.Dsa.Random.sampleStatus (draw s₁) = VG.Proof.Dsa.Random.sampleStatus (draw s₂))
    (O₁ : SampleOut s₁ 0 (draw s₁) t₁) (O₂ : SampleOut s₂ 0 (draw s₂) t₂)
    (ax₁ : t₁.gpr .eax = BitVec.ofNat 32 (VG.Proof.Dsa.Random.sampleStatus (draw s₁)))
    (ax₂ : t₂.gpr .eax = BitVec.ofNat 32 (VG.Proof.Dsa.Random.sampleStatus (draw s₂)))
    (inv₁ : I s₁ t₁.mem) (inv₂ : I s₂ t₂.mem)
    {tr₁ tr₂ : List Leak} {u₁ u₂ : State}
    (x₁ : Exec isa (sampledWith F.code) t₁ tr₁ u₁)
    (x₂ : Exec isa (sampledWith F.code) t₂ tr₂ u₂) : tr₁ = tr₂ := by
  unfold sampledWith at x₁ x₂
  cases x₁ with | seq c₁ b₁ =>
  cases x₂ with | seq c₂ b₂ =>
  have ct : RelCT isa (fun _ _ => True) (.block [.alu .cmp .eax (.imm 1)]) (fun _ _ => True) :=
    RelCT.taint (A := taint) (τr []) (fun _ _ _ => agree_regs (by simp)) (by taint_decide)
  have ec := (ct _ _ _ _ _ _ trivial c₁ c₂).1
  obtain ⟨P₁, z₁⟩ := post_of_exec (sampleCmp A₁ O₁ ax₁) c₁
  obtain ⟨P₂, z₂⟩ := post_of_exec (sampleCmp A₂ O₂ ax₂) c₂
  have branch : ∀ {a b : State}, a.zf = some (decide (VG.Proof.Dsa.Random.sampleStatus (draw s₁) = 1)) →
      b.zf = some (decide (VG.Proof.Dsa.Random.sampleStatus (draw s₂) = 1)) → eval .e a = eval .e b := by
    intro a b ha hb; simp only [eval, ha, hb, hs]
  cases b₁ with
  | iteF f₁ b₁ =>
    cases b₂ with
    | iteT f₂ b₂ => have bad := f₁.symm.trans ((branch z₁ z₂).trans f₂); cases bad
    | iteF _ b₂ => cases b₁ with | block b₁ => cases b₁; cases b₂ with | block b₂ => cases b₂; simp only [ec]
  | iteT f₁ b₁ =>
    cases b₂ with
    | iteF f₂ b₂ => have bad := f₁.symm.trans ((branch z₁ z₂).trans f₂); cases bad
    | iteT f₂ b₂ =>
      have st₁ : VG.Proof.Dsa.Random.sampleStatus (draw s₁) = 1 := by simpa only [eval, z₁, Option.some.injEq, decide_eq_true_eq] using f₁
      have st₂ : VG.Proof.Dsa.Random.sampleStatus (draw s₂) = 1 := hs ▸ st₁
      obtain ⟨k₁, h₁⟩ := scalar_of_status st₁
      obtain ⟨k₂, h₂⟩ := scalar_of_status st₂
      cases b₁ with | seq a₁ d₁ => cases d₁ with | seq d₁ w₁ =>
      cases b₂ with | seq a₂ d₂ => cases d₂ with | seq d₂ w₂ =>
      have ra := P₁.smp.choose_spec.ready
      have rb := P₂.smp.choose_spec.ready
      have ca : RelCT isa (Two (At Ready)) (.block deriveArgs) (fun _ _ => True) :=
        two_taint [.esp] (pins_at id fun _ _ _ h => h) (by taint_decide)
      have ea := (ca _ _ _ _ _ _ ⟨pubOf s₁, ⟨s₁, A₁, rfl, ra⟩, s₂, A₂, e.symm, rb⟩ a₁ a₂).1
      obtain ⟨rd₁, sl₁, res₁, args₁⟩ := post_of_exec (deriveArgs_step A₁ ra (P₁.nonce k₁ h₁)) a₁
      obtain ⟨rd₂, sl₂, res₂, args₂⟩ := post_of_exec (deriveArgs_step A₂ rb (P₂.nonce k₂ h₂)) a₂
      have rst := hr
      rw [result_eq A₁, result_eq A₂, hc₁, hc₂] at rst
      simp only [ite_true, h₁, h₂] at rst
      have rst' := (congrArg Spec.Dsa.signStatus res₁).trans
        (rst.trans (congrArg Spec.Dsa.signStatus res₂).symm)
      have i₁ := stable args₁ (by decide) ((post_of_exec (compare_mem 1 t₁) c₁).symm ▸ inv₁)
      have i₂ := stable args₂ (by decide) ((post_of_exec (compare_mem 1 t₂) c₂).symm ▸ inv₂)
      have ed := (timing _ _ _ _ _ _ ⟨s₁,s₂,A₁,A₂,e,hk,rd₁,rd₂,sl₁,sl₂,rst',hc₁,hc₂,i₁,i₂⟩ d₁ d₂).1
      obtain ⟨rw₁, _⟩ := post_of_exec (F.correct A₁ rd₁ sl₁ hc₁ i₁) d₁
      obtain ⟨rw₂, _⟩ := post_of_exec (F.correct A₂ rd₂ sl₂ hc₂ i₂) d₂
      have cw : RelCT isa (Two (At Ready)) (.block [.store (sp oStatus) .eax]) (fun _ _ => True) :=
        two_taint [.esp] (pins_at id fun _ _ _ h => h) (by taint_decide)
      have ew := (cw _ _ _ _ _ _ ⟨pubOf s₁, ⟨s₁, A₁, rfl, rw₁⟩, s₂, A₂, e.symm, rw₂⟩ w₁ w₂).1
      simp only [ec, ea, ed, ew]
end VG.Proof.Dsa.X86.KeyRandom

end

/-! ### `Dsa.X86.KeyRandom.Generate`, which the modules that import this one used -/

section

/-! ### `Dsa.X86.KeyRandom.CheckFrame`, which the modules that import this one used -/

section

/-! ### `Dsa.X86.KeyRandom.CheckArgs`, which the modules that import this one used -/

section

/-! # The domain checker's six outgoing arguments -/

@[expose] public section
namespace VG.Proof.Dsa.X86.KeyRandom.CheckCall
open VG VG.X86 VG.X86.Wp VG.Proof.Mont VG.Proof.Mont.X86 VG.Impl.Mont.X86
open VG.Impl.Dsa.X86 VG.Impl.Dsa.X86.KeyRandom VG.Impl.Dsa.X86.GenerateKey

def argsMem (s₀ : State) (m : Mem) : Mem :=
  ((((((m.writeW (off (rBase s₀) 0) (X86.arg s₀ 3)).writeW (off (rBase s₀) 4) (X86.arg s₀ 4)).writeW (off (rBase s₀) 8) (X86.arg s₀ 5)).writeW (off (rBase s₀) 12) (X86.arg s₀ 6)).writeW (off (rBase s₀) 16) (X86.arg s₀ 9)).writeW (off (rBase s₀) 20) (X86.arg s₀ 10))

theorem argsMem_slots (s₀ : State) (m : Mem) (sp : BitVec 32) :
    ∀ i < 6, slot (argsMem s₀ m) (rBase s₀) (4 * i) = callVal s₀ sp i := by
  intro i hi
  unfold argsMem
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
    simp (disch := decide) only [slot_write_self, slot_write_ne, Nat.reduceMul, callVal]

theorem argsMem_outs (s₀ : State) (m : Mem) : Outs (rBase s₀) [(0, 24)] m (argsMem s₀ m) := by
  unfold argsMem
  have e := fun {m : Mem} {d : Nat} (v : BitVec 32) (h : d + 4 ≤ 24) =>
    KeyRandom.store_in (rBase s₀) m (rs := [(0, 24)]) (o := 0) (n := 24) (d := d) v
      (List.mem_singleton_self _) (Nat.zero_le _) h (by omega_using [h])
  exact (((((e _ (by decide)).trans (e _ (by decide))).trans (e _ (by decide))).trans
    (e _ (by decide))).trans (e _ (by decide))).trans (e _ (by decide))

theorem checkArgs_ok {s₀ t : State} (A : KeyABI s₀) (h : Ready s₀ t) {is : List Instr}
    {Q : State → Prop}
    (k : ∀ u, Ready s₀ u → u.mem = argsMem s₀ t.mem → Keeps [.eax] t u → WP isa (.block is) u Q) :
    WP isa (.block (checkArgs ++ is)) t Q := by
  unfold checkArgs
  simp only [List.append_assoc]
  refine KeyRandom.copyArg_ok A h (by decide) (by decide) fun u1 h1 m1 k1 => ?_
  refine KeyRandom.copyArg_ok A h1 (by decide) (by decide) fun u2 h2 m2 k2 => ?_
  refine KeyRandom.copyArg_ok A h2 (by decide) (by decide) fun u3 h3 m3 k3 => ?_
  refine KeyRandom.copyArg_ok A h3 (by decide) (by decide) fun u4 h4 m4 k4 => ?_
  refine KeyRandom.copyArg_ok A h4 (by decide) (by decide) fun u5 h5 m5 k5 => ?_
  refine KeyRandom.copyArg_ok A h5 (by decide) (by decide) fun u6 h6 m6 k6 => ?_
  refine k u6 h6 ?_ ((((((k1).trans k2).trans k3).trans k4).trans k5).trans k6)
  rw [m6, m5, m4, m3, m2, m1]
  rfl

end VG.Proof.Dsa.X86.KeyRandom.CheckCall

end

end

/-! # The checker leaves the saved registers and consumption slots untouched -/

@[expose] public section
namespace VG.Proof.Dsa.X86.KeyRandom.CheckCall
open VG VG.X86 VG.Proof.Mont VG.Proof.Mont.X86
open VG.Impl.Dsa.X86 VG.Impl.Dsa.X86.KeyRandom

/-- The frame above its argument words is apart from where the call writes. -/
theorem call_frame_byte {s₀ : State} (A : KeyABI s₀) {m m' : Mem} (hf : Frame (callWrites s₀) m m')
    {d : Nat} (h₁ : 44 ≤ d) (h₂ : d < 120) : m' (off (rBase s₀) d) = m (off (rBase s₀) d) := by
  rw [rBase_off, rLow_off]
  have hs : (rStack s₀).Contains (off (rCall s₀) (88 + (24 + d))) 1 :=
    Offset.contains_base _ (by omega_using [h₂]) (by omega_using [h₂])
  refine hf _ fun r hr => ?_
  simp only [callWrites, callWr, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact A.stackScratchWide _ hs
  · rw [rLow_off]
    exact (Offset.disjoint (rCall s₀) (d := 88 + (24 + d)) (n := 1) (e := 88 + 24) (k := 24) (by omega_using [h₁])
      (by omega_using [h₂]) (by omega_using [])) _ (self_contains _)
  · exact (Offset.disjoint_base (rCall s₀) (d := 88 + (24 + d)) (n := 1) (k := 112) (by omega_using [])
      (by omega_using [h₂])) _ (self_contains _)

theorem call_frame_slot {s₀ : State} (A : KeyABI s₀) {m m' : Mem} (hf : Frame (callWrites s₀) m m')
    {d : Nat} (h₁ : 44 ≤ d) (h₂ : d + 4 ≤ 120) : slot m' (rBase s₀) d = slot m (rBase s₀) d :=
  Mem.readW_congr fun i hi => by
    have : i < 4 := hi
    rw [show off (rBase s₀) d + BitVec.ofNat 64 i = off (rBase s₀) (d + i) by
      rw [off, off, BitVec.add_assoc, BitVec.ofNat_add_ofNat]]
    exact call_frame_byte A hf (by omega_using [h₁]) (by omega_using [h₂, hi])

end VG.Proof.Dsa.X86.KeyRandom.CheckCall

end

end

/-! # Prepare and sample a private scalar after accepting the domain -/

-- Formerly `VerifiedGarbage/Proof/Dsa/X86/KeyRandom/Sampled.lean`, which only this module imported.
section

/-! # An accepted draw is derived once; exhaustion returns without derivation -/

section
namespace VG.Proof.Dsa.X86.KeyRandom
open VG VG.X86 VG.X86.Wp VG.Proof.Mont VG.Proof.Mont.X86 VG.Impl.Mont.X86
open VG.Impl.Dsa.X86 VG.Impl.Dsa.X86.KeyRandom VG.Impl.Dsa.X86.GenerateKey

theorem sampledWith_ok {I : State → Mem → Prop} (F : DeriveInvoke I) (stable : StableScratch I) {s₀ t : State} (A : KeyABI s₀) (hc : checked s₀ = true)
    (O : SampleOut s₀ 0 (draw s₀) t) (saved : Saved s₀ t.mem)
    (invariant : I s₀ t.mem)
    (eax : t.gpr .eax = BitVec.ofNat 32 (VG.Proof.Dsa.Random.sampleStatus (draw s₀))) :
    WP isa (sampledWith F.code) t (Fin s₀) := by
  obtain ⟨d, S⟩ := O.smp
  have h := S.ready
  have hql := rQBytes_le A
  have hle := sampleStatus_le (draw s₀)
  unfold sampledWith
  refine WP.seq (wp_cmpi fun u fv _ z => WP.block_nil ?_)
  have hu := h.fupd fv
  rw [eax, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, sub_beq (by omega) (by decide)] at z
  have Su := S.mem A hu fv.mem
  cases hsc : (draw s₀).scalar with
  | none =>
    have hst : VG.Proof.Dsa.Random.sampleStatus (draw s₀) ≠ 1 := by
      simp only [VG.Proof.Dsa.Random.sampleStatus, hsc]; split <;> simp
    refine WP.ite false (by simp only [eval, z, hst, decide_false]) (fun e => Bool.noConfusion e)
      (fun _ => WP.block_nil ?_)
    have R := result_eq A
    simp only [hc, ite_true, hsc] at R
    refine ⟨hu, ?_, ?_, ?_, by rw [fv.mem]; exact saved⟩
    · rw [R]; simpa only [Nat.zero_add] using Su.usedW
    · rw [R, fv.mem]; exact O.status
    · rw [R]; intro e; exact (hst e).elim
  | some k =>
    have hst : VG.Proof.Dsa.Random.sampleStatus (draw s₀) = 1 := by
      simp only [VG.Proof.Dsa.Random.sampleStatus, hsc]
    refine WP.ite true (by simp only [eval, z, hst, decide_true]) (fun _ => ?_) (fun e => Bool.noConfusion e)
    refine WP.seq (?_ : WP isa (.block (deriveArgs ++ [])) u _)
    refine deriveArgs_ok A hu fun v hv mv kv => WP.block_nil ?_
    have ov := argsMem_outs s₀ u.mem (u.gpr .esp)
    rw [← mv] at ov
    have C : CallSlots s₀ v := fun i hi => by
      rw [mv, kv.1 .esp (by decide)]; exact argsMem_slots s₀ _ _ i hi
    have scalar : Spec.Rsa.bytesAt v.mem (off (rBase s₀) oNonce) (rQBytes s₀).length =
        Spec.Dsa.encodeBE (rQBytes s₀).length k := by
      rw [outs_frame_bytes ov (by decide) (by unfold oNonce; omega), fv.mem]
      exact O.nonce k hsc
    have result := callResult_eq A hv scalar
    have Iv : I s₀ v.mem := stable ov (by decide) (by rw [fv.mem]; exact invariant)
    refine WP.seq (WP.mono (F.correct A hv C hc Iv) fun w ⟨hw, fw, _, ew, bw⟩ => ?_)
    have Sw := (Su.after_args A hv ov).after_call A hw fw
    have savedW : Saved s₀ w.mem := saved.of_slots fun e he he' => by
      rw [call_frame_slot A fw he (by omega), outs_high ov (e := 44) (by decide) he (by omega), fv.mem]
    rw [result] at ew bw
    refine wp_slot hw.rf (by decide) ew fun sf rf mf gf rd wr _ _ => WP.block_nil ?_
    have K : Keeps [] w sf := ⟨fun r _ => by rw [gf], rd, wr⟩
    have frame : Frame [rStack s₀] w.mem sf.mem := by rw [mf]; exact frame_store s₀ _ (by decide) _
    have R := result_eq A
    simp only [hc, ite_true, hsc] at R
    refine ⟨hw.congr K frame, ?_, ?_, ?_, ?_⟩
    · rw [R, mf, slot_write_ne _ _ _ (by decide) (by decide) (by decide)]
      simpa only [Nat.zero_add] using Sw.usedW
    · rw [R, mf, slot_write_self]
    · intro _
      rw [R]
      rw [rBytes_frame frame (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact A.stackOutWide.symm)
        (by have := A.outBound; omega)]
      exact bw
    · exact savedW.of_slots fun e he he' => by
        rw [mf, slot_write_ne _ _ _ (by unfold oStatus; omega) (by omega) (by unfold oStatus; omega)]

end VG.Proof.Dsa.X86.KeyRandom
end

end

@[expose] public section
namespace VG.Proof.Dsa.X86.KeyRandom
open VG VG.X86 VG.X86.Wp VG.Proof.Mont VG.Proof.Mont.X86 VG.Impl.Mont.X86
open VG.Impl.Dsa.X86 VG.Impl.Dsa.X86.KeyRandom VG.Impl.Dsa.X86.GenerateKey

theorem generateWith_ok {I : State → Mem → Prop} (F : DeriveInvoke I) (stable : StableScratch I) {s₀ t : State} (A : KeyABI s₀) (h : Ready s₀ t)
    (hc : checked s₀ = true) (saved : Saved s₀ t.mem) (used : slot t.mem (rBase s₀) oUsed = 0)
    (invariant : I s₀ t.mem) :
    WP isa (generateWith F.code) t (Fin s₀) := by
  have hq := checked_q hc
  have hql := rQBytes_le A
  have hfit := VG.Proof.Dsa.significant_fits (rQBytes s₀)
  unfold generateWith
  refine WP.seq (WP.mono (prepare_ok A h) fun u ⟨ax, P, hu, ou, _⟩ => ?_)
  have low : ∀ d, d + 4 ≤ oQ → slot u.mem (rBase s₀) d = slot t.mem (rBase s₀) d := fun d hd =>
    outs_low ou (by decide) hd (by unfold oQ at hd; omega_using [hd])
  refine WP.seq (wp_cmpi fun v fv _ z => WP.block_nil ?_)
  have hv := hu.fupd fv
  have savedV : Saved s₀ v.mem := by
    rw [fv.mem]; exact saved.of_slots fun d _ hd => low d (by unfold oQ; omega_using [hd])
  have usedV : slot v.mem (rBase s₀) oUsed = 0 := by rw [fv.mem, low _ (by decide)]; exact used
  have prepared := P hq
  rw [ax] at z
  change 1 < Spec.Dsa.decodeBE (rQBytes s₀) at hq
  simp only [hq, ite_true] at z
  refine WP.ite false (by simp only [eval, z]; rfl) (fun e => Bool.noConfusion e) (fun _ => ?_)
  have initial : Smp s₀ 0 (slot v.mem (rBase s₀) oDraws).toNat v := by
    refine ⟨hv, by rw [fv.mem]; exact prepared.q, by rw [fv.mem]; exact prepared.width,
      by rw [fv.mem]; exact prepared.mask, usedV, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq],
      fun i hi => by rw [fv.mem]; exact prepared.nonce i (by omega_using [hql, hi]), Nat.zero_le _⟩
  refine WP.seq (WP.mono (sample_ok A initial hq) fun w ⟨O, eax, _, ow, _⟩ => ?_)
  rw [← draw_spl] at O eax
  have Iv : I s₀ v.mem := by rw [fv.mem]; exact stable ou (by decide) invariant
  exact sampledWith_ok F stable A hc O (savedV.of_slots fun d _ hd => outs_low ow (by decide) hd (by omega_using [hd]))
    (stable ow (by decide) Iv) eax

end VG.Proof.Dsa.X86.KeyRandom

end

end

/-! # Sampling and derivation follow the disclosed trace -/
@[expose] public section
namespace VG.Proof.Dsa.X86.KeyRandom
open VG VG.X86 VG.X86.Wp VG.Proof.Mont VG.Proof.Mont.X86 VG.Impl.Mont.X86
open VG.Impl.Dsa.X86 VG.Impl.Dsa.X86.KeyRandom VG.Impl.Dsa.X86.GenerateKey

theorem prepared_step {s t : State} (A : KeyABI s) (h : Ready s t) (hc : checked s = true)
    (used : slot t.mem (rBase s) oUsed = 0) :
    WP isa (.seq prepare (.block [.alu .cmp .eax (.imm 0)])) t fun u =>
      (∃ d, Smp s 0 d u) ∧ u.zf = some false := by
  have hql := rQBytes_le A
  have hq := checked_q hc
  refine WP.seq (WP.mono (prepare_ok A h) fun u ⟨ax, P, hu, ou, _⟩ => ?_)
  refine wp_cmpi fun v fv _ z => WP.block_nil ?_
  have hv := hu.fupd fv
  have usedV : slot v.mem (rBase s) oUsed = 0 := by
    rw [fv.mem, outs_low ou (e := oQ) (by decide) (by decide) (by decide)]; exact used
  have prepared := P hq
  rw [ax] at z
  change 1 < Spec.Dsa.decodeBE (rQBytes s) at hq
  simp only [hq, ite_true] at z
  refine ⟨⟨(slot v.mem (rBase s) oDraws).toNat, ?_⟩, ?_⟩
  · exact ⟨hv, by rw [fv.mem]; exact prepared.q, by rw [fv.mem]; exact prepared.width,
      by rw [fv.mem]; exact prepared.mask, usedV, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq],
      fun i hi => by rw [fv.mem]; exact prepared.nonce i (by omega_using [hql, hi]), Nat.zero_le _⟩
  · rw [z]; rfl

theorem generateWith_ct {I : State → Mem → Prop} (F : DeriveInvoke I)
    (stable : StableScratch I) (timing : DeriveInvokeCT F) {s₁ s₂ t₁ t₂ : State}
    (A₁ : KeyABI s₁) (A₂ : KeyABI s₂) (e : pubOf s₁ = pubOf s₂)
    (hk : keyLeak s₁ = keyLeak s₂) (hc₁ : checked s₁ = true) (hc₂ : checked s₂ = true)
    (hr : (rResult s₁).status = (rResult s₂).status) (ht : (rResult s₁).trace = (rResult s₂).trace)
    (R₁ : Ready s₁ t₁) (R₂ : Ready s₂ t₂)
    (used₁ : slot t₁.mem (rBase s₁) oUsed = 0) (used₂ : slot t₂.mem (rBase s₂) oUsed = 0)
    (inv₁ : I s₁ t₁.mem) (inv₂ : I s₂ t₂.mem)
    {tr₁ tr₂ : List Leak} {u₁ u₂ : State}
    (x₁ : Exec isa (generateWith F.code) t₁ tr₁ u₁)
    (x₂ : Exec isa (generateWith F.code) t₂ tr₂ u₂) : tr₁ = tr₂ := by
  have htr : (draw s₁).trace = (draw s₂).trace := by rw [← draw_trace A₁ hc₁, ← draw_trace A₂ hc₂, ht]
  unfold generateWith at x₁ x₂
  cases x₁ with | seq p₁ r₁ => cases r₁ with | seq c₁ b₁ =>
  cases x₂ with | seq p₂ r₂ => cases r₂ with | seq c₂ b₂ =>
  have ep := (prepare_ct _ _ _ _ _ _ ⟨pubOf s₁, ⟨s₁, A₁, rfl, R₁⟩, s₂, A₂, e.symm, R₂⟩ p₁ p₂).1
  have ct : RelCT isa (fun _ _ => True) (.block [.alu .cmp .eax (.imm 0)]) (fun _ _ => True) :=
    RelCT.taint (A := taint) (τr []) (fun _ _ _ => agree_regs (by simp)) (by taint_decide)
  have ec := (ct _ _ _ _ _ _ trivial c₁ c₂).1
  obtain ⟨⟨d₁, S₁⟩, z₁⟩ := post_of_exec (prepared_step A₁ R₁ hc₁ used₁) (.seq p₁ c₁)
  obtain ⟨⟨d₂, S₂⟩, z₂⟩ := post_of_exec (prepared_step A₂ R₂ hc₂ used₂) (.seq p₂ c₂)
  obtain ⟨_, _, _, op₁, _⟩ := post_of_exec (prepare_ok A₁ R₁) p₁
  obtain ⟨_, _, _, op₂, _⟩ := post_of_exec (prepare_ok A₂ R₂) p₂
  have ip₁ := stable op₁ (by decide) inv₁
  have ip₂ := stable op₂ (by decide) inv₂
  rw [← post_of_exec (compare_mem 0 _) c₁] at ip₁
  rw [← post_of_exec (compare_mem 0 _) c₂] at ip₂
  cases b₁ with
  | iteT f₁ _ => simp only [eval, z₁] at f₁; contradiction
  | iteF _ b₁ =>
  cases b₂ with
  | iteT f₂ _ => simp only [eval, z₂] at f₂; contradiction
  | iteF _ b₂ =>
  cases b₁ with | seq sa₁ sd₁ =>
  cases b₂ with | seq sa₂ sd₂ =>
  have es := (sample_ct _ _ _ _ _ _ ⟨⟨pubOf s₁, 0, (draw s₁).trace⟩,
    ⟨s₁, A₁, rfl, ⟨d₁, S₁⟩, checked_q hc₁, by rw [← draw_spl]⟩,
    s₂, A₂, e.symm, ⟨d₂, S₂⟩, checked_q hc₂, by rw [← draw_spl, htr]⟩ sa₁ sa₂).1
  obtain ⟨O₁, ax₁, _, os₁, _⟩ := post_of_exec (sample_ok A₁ S₁ (checked_q hc₁)) sa₁
  obtain ⟨O₂, ax₂, _, os₂, _⟩ := post_of_exec (sample_ok A₂ S₂ (checked_q hc₂)) sa₂
  rw [← draw_spl] at O₁ ax₁ O₂ ax₂
  have ed := sampledWith_ct F stable timing A₁ A₂ e hk hc₁ hc₂ hr (sample_status_eq e htr) O₁ O₂ ax₁ ax₂ (stable os₁ (by decide) ip₁) (stable os₂ (by decide) ip₂) sd₁ sd₂
  simp only [ep, ec, es, ed]
end VG.Proof.Dsa.X86.KeyRandom

end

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
      .mov .edi (.mem (sp oSaveEdi)),
      .mov .eax (.mem (sp oStatus))] : List Instr))) fun _ _ => True := by
  show RelCT isa _ (.block ((clearNonce ++ [.mov .edx (.mem (KeyRandom.arg aUsed))]) ++
    [.mov .eax (.mem (sp oUsed)), .store (at_ .edx 0) .eax, .mov .eax (.imm 0), .store (at_ .edx 4) .eax,
      .mov .ebx (.mem (sp oSaveEbx)), .mov .esi (.mem (sp oSaveEsi)),
      .mov .edi (.mem (sp oSaveEdi)),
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
    (allocated_gpr _ _ (by decide)) (allocated_gpr _ _ (by decide)))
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
      (allocated_gpr _ _ (by decide)) (allocated_gpr _ _ (by decide)))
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
  have hn : 0 < KeyRandom.frameBytes ∧ KeyRandom.frameBytes ≤ frameMax ∧ KeyRandom.frameBytes % 4 = 0 := by decide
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
    (allocated_gpr _ _ (by decide)) (allocated_gpr _ _ (by decide)))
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

theorem bodyWith_fp (check derive : Prog isa) (C : noFp check = true) (D : noFp derive = true) :
    noFp (bodyWith check derive) = true := by
  unfold bodyWith generateWith sampledWith
  exact noFp_seq (by decide +kernel) (noFp_seq C (noFp_seq (by decide +kernel) (noFp_seq
    (noFp_ite (by decide +kernel) (noFp_seq (by decide +kernel) (noFp_seq (by decide +kernel)
      (noFp_ite (by decide +kernel) (noFp_seq (by decide +kernel) (noFp_seq (by decide +kernel)
        (noFp_ite (noFp_seq (by decide +kernel) (noFp_seq D (by decide +kernel))) (by decide +kernel))))))))
    (by decide +kernel))))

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
  refine ⟨hF.ready.congr (rs := []) ⟨fun _ _ => rfl, rfl, rfl⟩ fl, hF.eax, hF.ebx, hF.esi, hF.edi,
    ?_, ?_, ?_⟩
  · rw [← hF.out]
    exact VG.Proof.Dsa.X86.rBytes_frame fl (fun r hr => by rw [List.mem_singleton.mp hr]; exact A.stackOutWide.symm)
      (by omega_using [])
  · rw [← hF.usedLo]; exact slot_eq 0 (by decide)
  · rw [← hF.usedHi]; exact slot_eq 4 (by decide)

theorem codeWith_ok {I : State → Mem → Prop} (C : CheckInvoke I) (D : DeriveInvoke I)
    (stable : StableScratch I) (nc : NoSp C.code) (nd : NoSp D.code)
    (fc : noFp C.code = true) (fd : noFp D.code = true) {s₀ : State} (A : KeyABI s₀) :
    WP isa (codeWith C.code D.code) s₀ fun s' => ∃ u, (Finished s₀ u ∧ u.gpr .ebp = s₀.gpr .ebp) ∧ s' = freed KeyRandom.frameBytes u := by
  obtain hsub : Region.Sub (below (s₀.gpr .esp) KeyRandom.frameBytes) (rStack s₀) := by
    show Region.Sub ⟨(s₀.gpr .esp - BitVec.ofNat 32 KeyRandom.frameBytes).setWidth 64, KeyRandom.frameBytes⟩ _
    rw [alloc_base A, rBase, rLow_off]; exact Offset.sub_base _ (by decide)
  exact WP.alloc ⟨by decide, by decide, by decide⟩ (by have := A.stackLow; unfold KeyRandom.frameBytes; omega_using [this])
    (bodyWith_noSp C.code D.code nc nd) (WP.gpr (bodyWith_ok C D stable A)
      (noFp_instrs (bodyWith_fp C.code D.code fc fd))) fun u m uu hu fl =>
      ⟨_, ⟨hu.1.release A (fl.sub fun r hr => ⟨rStack s₀, List.mem_singleton_self _, by
        rw [List.mem_singleton.mp hr]; exact hsub⟩) uu, hu.2.trans (allocated_gpr _ _ (by decide))⟩, rfl⟩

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
    (stable : StableScratch I) (nc : NoSp C.code) (nd : NoSp D.code)
    (fc : noFp C.code = true) (fd : noFp D.code = true) (s : State) (hpre : (Spec.Dsa.generateKeyContract abi 232).pre s) :
    ∃ t s', Exec isa (codeWith C.code D.code) s t s' ∧ abiPreserved s s' ∧
      (Spec.Dsa.generateKeyContract abi 232).post s s' := by
  have A := keyABI_of hpre
  obtain ⟨t, s', he, u, ⟨hF, hbp⟩, rfl⟩ := codeWith_ok C D stable nc nd fc fd A
  refine ⟨t, _, he, ⟨fun r hr => ?_, ?_⟩, ?_⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · rw [freed_gpr _ _ (by decide)]; exact hF.ebx
    · rw [freed_gpr _ _ (by decide)]; exact hF.esi
    · rw [freed_gpr _ _ (by decide)]; exact hF.edi
    · rw [freed_gpr _ _ (by decide)]; exact hbp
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
