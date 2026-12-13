module

public import VerifiedGarbage.Impl.Dsa.X86.GenerateKey
public import VerifiedGarbage.Proof.Dsa.X86.KeyRandom.CTDefs
public import VerifiedGarbage.Proof.Dsa.X86.KeyRandom.CheckCall
public import VerifiedGarbage.Proof.Dsa.X86.KeyRandom.Finish
public import VerifiedGarbage.Proof.Dsa.X86.KeyRandom.Invoke
public import VerifiedGarbage.Proof.Dsa.X86.KeyRandom.InvokeTiming
public import VerifiedGarbage.Proof.Dsa.X86.KeyRandom.Result
public import VerifiedGarbage.Proof.Mont.Words32
import VerifiedGarbage.Proof.Dsa.RandomTraceResult
import VerifiedGarbage.Proof.Dsa.X86.KeyRandom.CallArgs
import VerifiedGarbage.Proof.Dsa.X86.KeyRandom.CallResult
import VerifiedGarbage.Proof.Dsa.X86.KeyRandom.Copy
import VerifiedGarbage.Proof.Dsa.X86.KeyRandom.DrawCT
import VerifiedGarbage.Proof.Dsa.X86.KeyRandom.Sample
import VerifiedGarbage.Proof.Dsa.X86.KeyRandom.SampleCT
import VerifiedGarbage.Proof.Dsa.X86.KeyRandom.State
import VerifiedGarbage.Proof.Dsa.X86.RandomAttempt
import VerifiedGarbage.Proof.Framework.Offset
public meta import VerifiedGarbage.Impl.Dsa.X86.GenerateKey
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
