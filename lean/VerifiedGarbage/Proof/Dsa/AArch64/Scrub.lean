module

public import VerifiedGarbage.Impl.Dsa.AArch64.Fn
public import VerifiedGarbage.Impl.Dsa.AArch64.GenerateKey
public import VerifiedGarbage.Proof.Dsa.AArch64.GenerateKeyCorrect
public import VerifiedGarbage.Proof.Dsa.AArch64.Generation.RefillVerified
public import VerifiedGarbage.Proof.Dsa.AArch64.RandomPrepareCT
public import VerifiedGarbage.Proof.Dsa.AArch64.RandomSignCode
public import VerifiedGarbage.Proof.Dsa.AArch64.RandomSignVerified
public import VerifiedGarbage.Proof.Dsa.Contract
public import VerifiedGarbage.Proof.Dsa.Local
public import VerifiedGarbage.Proof.Dsa.ParameterPublic
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Spec.Dsa.Derive
public import VerifiedGarbage.Spec.Dsa.Generate
public import VerifiedGarbage.Spec.Dsa.Prevalidated
public import VerifiedGarbage.Spec.Dsa.PrevalidatedSign
import Aesop.BuiltinRules
import VerifiedGarbage.Proof.Bignum.AArch64.MontCore
import VerifiedGarbage.Proof.Bignum.Octets
import VerifiedGarbage.Proof.Framework.AArch64.FramedArgs
import VerifiedGarbage.Proof.Dsa.AArch64.ParametersVerified
import VerifiedGarbage.Proof.Dsa.AArch64.RandomMemory
import VerifiedGarbage.Proof.Dsa.AArch64.RandomSample
import VerifiedGarbage.Proof.Dsa.AArch64.RandomSampleAgreement
import VerifiedGarbage.Proof.Dsa.AArch64.RandomSignCallMemory
import VerifiedGarbage.Proof.Dsa.AArch64.RandomSignFinishAgreement
import VerifiedGarbage.Proof.Dsa.AArch64.RandomSignSingleCT
import VerifiedGarbage.Proof.Dsa.AArch64.Run
import VerifiedGarbage.Proof.Dsa.RandomTraceResult
import VerifiedGarbage.Proof.Ffdh.AArch64.Scrub
import VerifiedGarbage.Proof.Framework.AArch64.RelCT
import VerifiedGarbage.Proof.Framework.AArch64.SideFillN
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.TaintBatch
import VerifiedGarbage.Proof.Sha3.AArch64.EntryS
meta import Aesop.BuiltinRules
meta import VerifiedGarbage.Impl.Dsa.AArch64.GenerateKey
meta import VerifiedGarbage.Proof.Bignum.AArch64.MontCore
meta import VerifiedGarbage.Proof.Dsa.AArch64.Run
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.RelCT
meta import VerifiedGarbage.Proof.Framework.TaintBatch

/-! ### `Dsa.AArch64.GenerateKeyBlockCT`, which only this module used -/

section

/-! # Key generation's straight-line pieces: only the stack pointer is public in them -/

@[expose] public section
namespace VG.Proof.Dsa.AArch64
open VG VG.AArch64 VG.Proof.Bignum VG.Proof.Bignum.AArch64 VG.Proof.MlKem.AArch64
open VG.Impl.Dsa.AArch64

theorem keygen_head_ct : RelCT isa (fun s t => s.sp = t.sp)
    (.block (GenerateKey.entry ++ GenerateKey.checkArgs)) (fun _ _ => True) :=
  (two_taint (Φ := fun (B : Addr) s => s.sp = B) [] (by intro _ _ _ _ _ _ h; cases h) (by taint_decide)).mono
    (fun s _ h => ⟨s.sp, rfl, h.symm, h⟩) (fun _ _ _ => trivial)

theorem keygen_testCheck_ct : RelCT isa (fun s t => s.sp = t.sp)
    (.block [.ldrSp .x30 RandomSign.oLink, .logic .orr .w .x0 .x0 .x0]) (fun _ _ => True) :=
  (two_taint (Φ := fun (B : Addr) s => s.sp = B) [] (by intro _ _ _ _ _ _ h; cases h) (by taint_decide)).mono
    (fun s _ h => ⟨s.sp, rfl, h.symm, h⟩) (fun _ _ _ => trivial)

theorem keygen_storeStatus_ct : RelCT isa (fun s t => s.sp = t.sp)
    (.block (Random.store Random.oStatus .x0 ++ ([.subImm .x .x4 .x0 1] : List Instr))) (fun _ _ => True) :=
  (two_taint (Φ := fun (B : Addr) s => s.sp = B) [] (by intro _ _ _ _ _ _ h; cases h) (by taint_decide)).mono
    (fun s _ h => ⟨s.sp, rfl, h.symm, h⟩) (fun _ _ _ => trivial)

theorem keygen_deriveArgs_ct : RelCT isa (fun s t => s.sp = t.sp)
    (.block GenerateKey.deriveArgs) (fun _ _ => True) :=
  (two_taint (Φ := fun (B : Addr) s => s.sp = B) [] (by intro _ _ _ _ _ _ h; cases h) (by taint_decide)).mono
    (fun s _ h => ⟨s.sp, rfl, h.symm, h⟩) (fun _ _ _ => trivial)

theorem keygen_keepStatus_ct : RelCT isa (fun s t => s.sp = t.sp)
    (.block GenerateKey.keepStatus) (fun _ _ => True) :=
  (two_taint (Φ := fun (B : Addr) s => s.sp = B) [] (by intro _ _ _ _ _ _ h; cases h) (by taint_decide)).mono
    (fun s _ h => ⟨s.sp, rfl, h.symm, h⟩) (fun _ _ _ => trivial)

end VG.Proof.Dsa.AArch64

end

end

/-! ### `Dsa.AArch64.GenerateKeyPublic`, which only this module used -/

section

/-! # Key generation's public inputs, and what its leak fixes -/

@[expose] public section
namespace VG.Proof.Dsa.AArch64
open VG VG.AArch64 VG.Proof.Bignum VG.Proof.Bignum.AArch64
open VG.Impl.Dsa.AArch64

structure KeygenPublicAgree (s t : State) : Prop where
  sp : s.sp = t.sp
  regs : ∀ r ∈ argRegs, s.gpr r = t.gpr r
  args : ∀ i < 3, stackArg s i = stackArg t i
  params : (keygenInput s).params = (keygenInput t).params

theorem KeygenPublicAgree.base {s t : State} (h : KeygenPublicAgree s t) : randomBase s = randomBase t := by
  unfold randomBase
  rw [h.sp]

theorem KeygenPublicAgree.pLen {s t : State} (h : KeygenPublicAgree s t) :
    (keygenInput s).pLen = (keygenInput t).pLen :=
  congrArg BitVec.toNat (h.regs .x5 (by decide))

theorem KeygenPublicAgree.qLen {s t : State} (h : KeygenPublicAgree s t) :
    (keygenInput s).qLen = (keygenInput t).qLen :=
  congrArg BitVec.toNat (h.regs .x6 (by decide))

theorem KeygenPublicAgree.checked {s t : State} (h : KeygenPublicAgree s t) : keygenChecked s = keygenChecked t := by
  unfold keygenChecked
  rw [h.pLen, h.qLen, h.params]

theorem KeygenPublicAgree.qBytes {s t : State} (h : KeygenPublicAgree s t) : keygenQBytes s = keygenQBytes t := by
  unfold keygenQBytes
  rw [h.pLen, h.qLen, h.params]

theorem keygen_public_related {extra : Nat} {s t : State}
    (h : (Spec.Dsa.generateKeyContract abi (extra + 256)).pub s t) :
    KeygenPublicAgree s t ∧ (keygenResult s).status = (keygenResult t).status ∧
      (keygenResult s).used = (keygenResult t).used ∧ (keygenResult s).trace = (keygenResult t).trace := by
  sig_pub [Spec.Dsa.generateKeyContract, Spec.Dsa.generateKeySig, abi, argRegs, keygenStackArgs] at h
  simp only [List.getD_cons_succ, List.getD_cons_zero] at h
  obtain ⟨hsp, hleak, hdi, hsi, hdx, hcx, h8, h9, h6, h7, a0, a1, a2⟩ := h
  have hregs : ∀ r ∈ argRegs, s.gpr r = t.gpr r := by
    intro r hr
    simp only [argRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hdi, hsi, hdx, hcx, h8, h9, h6, h7]
  have hargs : ∀ i < 3, stackArg s i = stackArg t i := by
    intro i hi
    have hc : i = 0 ∨ i = 1 ∨ i = 2 := by omega_using [hi]
    rcases hc with rfl | rfl | rfl
    exacts [a0, a1, a2]
  change ((keygenInput s).params.map (·.toNat) ++ [(keygenResult s).status, (keygenResult s).used] ++
      (keygenResult s).trace) = ((keygenInput t).params.map (·.toNat) ++
      [(keygenResult t).status, (keygenResult t).used] ++ (keygenResult t).trace) at hleak
  rw [List.append_assoc, List.append_assoc] at hleak
  have hlen : ((keygenInput s).params.map (·.toNat)).length = ((keygenInput t).params.map (·.toNat)).length := by
    simp only [keygenInput, List.length_map, bytesAt_length, h8]
  obtain ⟨hp, hrest⟩ := List.append_inj hleak hlen
  have hp' := (List.map_inj_right (fun _ _ h => BitVec.toNat_inj.1 h)).1 hp
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hrest
  exact ⟨⟨hsp, hregs, hargs, hp'⟩, hrest⟩

theorem keygen_sample_trace_le (q fuel : Nat) (rand : List Byte) :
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

/-- The sampler's trace is the result's trace without the derivation's mark. -/
theorem keygen_draw_trace {extra : Nat} {s : State} (h : GenerateKeyABI extra s) (hc : keygenChecked s = true) :
    (keygenResult s).trace.filter (fun x => decide (x ≤ 4)) = (keygenDraw s).trace := by
  have hle := keygen_sample_trace_le (Spec.Dsa.decodeBE (keygenQBytes s)) 128 (keygenInput s).rand
  rw [keygen_result_checked h hc]
  cases (keygenDraw s).scalar with
  | none => exact List.filter_eq_self.mpr fun x hx => decide_eq_true (hle x hx)
  | some k =>
    dsimp only
    rw [List.filter_append, List.filter_eq_self.mpr fun x hx => decide_eq_true (hle x hx)]
    split <;> exact List.append_nil _

end VG.Proof.Dsa.AArch64

end

end

/-! ### `Dsa.AArch64.GenerateKeyGenerateCT`, which only this module used -/

section

/-! ### `Dsa.AArch64.GenerateKeyCallCT`, which only this module used -/

section

/-! # Key generation's calls, by their callees' leakage contracts -/

@[expose] public section
namespace VG.Proof.Dsa.AArch64
open VG VG.AArch64 VG.Proof.Bignum VG.Proof.Bignum.AArch64
open VG.Impl.Dsa.AArch64

/-- The registers the domain check is called with. -/
def KeygenCheckRegs (s t : State) : Prop :=
  t.gpr .x0 = s.gpr .x3 ∧ t.gpr .x1 = s.gpr .x4 ∧ t.gpr .x2 = s.gpr .x5 ∧
    t.gpr .x3 = s.gpr .x6 ∧ t.gpr .x4 = stackArg s 1 ∧ t.gpr .x5 = stackArg s 2

def KeygenCheckRelated (v : Backend) (a b : State) : Prop :=
  ∃ s t, ∃ hs : GenerateKeyABI v.stack s, ∃ ht : GenerateKeyABI v.stack t,
    KeygenState hs 0 a ∧ KeygenState ht 0 b ∧ KeygenCheckRegs s a ∧ KeygenCheckRegs t b ∧
    KeygenPublicAgree s t

theorem keygen_check_ct (v : Backend) : RelCT isa (KeygenCheckRelated v)
    (.call (keygenCheckName v) (Generate.checkParameters v.mul)) (fun _ _ => True) := by
  apply VG.AArch64.RelCT.callExDit v.parametersVerified.1 v.parametersVerified.2.1 v.parametersNoDit (fun _ _ h => h)
  intro a b ⟨s, t, hs, ht, ha, hb, ⟨a1, a2, a3, a4, a5, a6⟩, ⟨b1, b2, b3, b4, b5, b6⟩, hp⟩
  obtain ⟨hca, hwa⟩ := keygen_check_covers hs ha.rd ha.wr
  obtain ⟨hcb, hwb⟩ := keygen_check_covers ht hb.rd hb.wr
  refine ⟨keygenCheckRd s, keygenCheckWr s, keygenCheckRd t, keygenCheckWr t,
    keygen_check_pre hs ha.sp a1 a2 a3 a4 a5 a6, keygen_check_pre ht hb.sp b1 b2 b3 b4 b5 b6, ?_,
    hca, hwa, hcb, hwb⟩
  sig_pub [Proof.Dsa.checkParametersContract, Proof.Dsa.checkParametersSig, abi, argRegs, stackArgs_zero]
  rw [a1, a2, b1, b2, keygen_bytes_params ha, keygen_bytes_params hb, hp.params,
    a3, a4, a5, a6, b3, b4, b5, b6, ha.sp, hb.sp, hp.base]
  exact ⟨rfl, rfl, hp.regs .x3 (by decide), hp.regs .x4 (by decide), hp.regs .x5 (by decide),
    hp.regs .x6 (by decide), hp.args 1 (by decide), hp.args 2 (by decide)⟩

/-- The registers and outgoing words the derivation is called with. -/
def KeygenDeriveRegs (s t : State) : Prop :=
  t.gpr .x0 = s.gpr .x0 ∧ t.gpr .x1 = s.gpr .x1 ∧ t.gpr .x2 = s.gpr .x3 ∧ t.gpr .x3 = s.gpr .x4 ∧
    t.gpr .x4 = s.gpr .x5 ∧ t.gpr .x5 = off (randomBase s) Random.oNonce ∧
    t.gpr .x6 = s.gpr .x6 ∧ t.gpr .x7 = stackArg s 1 ∧
    word t.mem (randomBase s) 0 = stackArg s 2

/-- The derivation's status from the x in the frame. -/
def keygenDeriveStatus (s a : State) : Nat :=
  Spec.Dsa.signStatus (Spec.Dsa.deriveKeyBytes (keygenInput s).pLen (keygenInput s).qLen (keygenInput s).params
    (Spec.Rsa.bytesAt a.mem (off (randomBase s) Random.oNonce) (s.gpr .x6).toNat))

def KeygenDeriveRelated (v : Backend) (a b : State) : Prop :=
  ∃ s t, ∃ hs : GenerateKeyABI v.stack s, ∃ ht : GenerateKeyABI v.stack t, ∃ ua ub : Nat,
    KeygenState hs ua a ∧ KeygenState ht ub b ∧ KeygenDeriveRegs s a ∧ KeygenDeriveRegs t b ∧
    KeygenPublicAgree s t ∧ keygenDeriveStatus s a = keygenDeriveStatus t b ∧
    Spec.Dsa.checkParametersBytes (keygenInput s).pLen (keygenInput s).qLen (keygenInput s).params = true ∧
    Spec.Dsa.checkParametersBytes (keygenInput t).pLen (keygenInput t).qLen (keygenInput t).params = true

theorem keygen_derive_ct (v : Backend) : RelCT isa (KeygenDeriveRelated v)
    (.call (keygenDeriveName v) (Generate.deriveChecked v.mul)) (fun _ _ => True) := by
  apply VG.AArch64.RelCT.callExDit v.deriveCheckedVerified.1 v.deriveCheckedVerified.2.1 v.deriveCheckedNoDit (fun _ _ h => h)
  intro a b ⟨s, t, hs, ht, _, _, ha, hb, ⟨a1, a2, a3, a4, a5, a6, a7, a8, aw⟩, ⟨b1, b2, b3, b4, b5, b6, b7, b8, bw⟩, hp, hst,
    hcs, hct⟩
  obtain ⟨hca, hwa⟩ := keygen_derive_covers hs ha.rd ha.wr
  obtain ⟨hcb, hwb⟩ := keygen_derive_covers ht hb.rd hb.wr
  refine ⟨keygenDeriveRd s, keygenDeriveWr s, keygenDeriveRd t, keygenDeriveWr t,
    keygen_derive_checked_pre hs ha.sp aw a1 a2 a3 a4 a5 a6 a7 a8 (keygen_bytes_params ha) hcs,
    keygen_derive_checked_pre ht hb.sp bw b1 b2 b3 b4 b5 b6 b7 b8 (keygen_bytes_params hb) hct, ?_,
    hca, hwa, hcb, hwb⟩
  have hA : stackArg (a.callEntry.withRegions (keygenDeriveRd s) (keygenDeriveWr s)) 0 = stackArg s 2 :=
    (random_call_stackArg ha.sp _ _ 0).trans aw
  have hB : stackArg (b.callEntry.withRegions (keygenDeriveRd t) (keygenDeriveWr t)) 0 = stackArg t 2 :=
    (random_call_stackArg hb.sp _ _ 0).trans bw
  sig_pub [Spec.Dsa.deriveKeyDomainCheckedContract, Spec.Dsa.deriveKeySig, abi, argRegs, deriveStackArgs]
  simp only [stackArg_withDit, hA, hB, List.getD_cons_succ, List.getD_cons_zero]
  rw [a3, a4, a5, a6, a7, a8, b3, b4, b5, b6, b7, b8,
    keygen_bytes_params ha, keygen_bytes_params hb, a1, a2, b1, b2, ha.sp, hb.sp]
  refine ⟨by rw [hp.base], ?_, hp.regs .x0 (by decide), hp.regs .x1 (by decide), hp.regs .x3 (by decide),
    hp.regs .x4 (by decide), hp.regs .x5 (by decide), by rw [hp.base], hp.regs .x6 (by decide), hp.args 1 (by decide),
    hp.args 2 (by decide)⟩
  have hst' := hst
  unfold keygenDeriveStatus at hst'
  change List.map _ (keygenInput s).params ++ [Spec.Dsa.signStatus (Spec.Dsa.deriveKeyBytes (keygenInput s).pLen
    (keygenInput s).qLen _ _)] = List.map _ (keygenInput t).params ++ [Spec.Dsa.signStatus
    (Spec.Dsa.deriveKeyBytes (keygenInput t).pLen (keygenInput t).qLen _ _)]
  rw [hst', hp.params]

end VG.Proof.Dsa.AArch64

end

end

/-! # Key generation's sampling and derivation leak only its public trace -/

@[expose] public section
namespace VG.Proof.Dsa.AArch64
open VG VG.AArch64 VG.Proof.Bignum VG.Proof.Bignum.AArch64 VG.Proof.MlKem.AArch64
open VG.Impl.Dsa.AArch64

theorem keygen_prepare_pre {extra : Nat} {s t : State} {h : GenerateKeyABI extra s}
    (ht : KeygenState h 0 t) (hQ : word t.mem (randomBase s) Random.oQ = s.gpr .x3 + s.gpr .x5) :
    RandomPreparePre ⟨randomBase s, s.gpr .x3 + s.gpr .x5, keygenQBytes s⟩ t := by
  have hl := h.lengths
  unfold Spec.Dsa.lengthsValid at hl
  refine ⟨ht.scr, ht.sp, hQ, ?_, ?_, ?_, ?_⟩
  · simpa only [Random.oQLen, keygen_q_length h, ofNat_toNat64] using
      ht.saved (88, s.gpr .x6) (by simp [keygenSavedValues])
  · have hh := random_src_take (random_src_drop ht.params (keygenInput s).pLen) (keygenInput s).qLen
    simpa only [keygenQBytes, keygenInput, ofNat_toNat64] using hh
  · change 0 < (keygenQBytes s).length
    rw [keygen_q_length h]
    omega_using [hl]
  · change (keygenQBytes s).length < 2 ^ 64
    rw [keygen_q_length h]
    exact (s.gpr .x6).isLt

theorem keygen_deriveArgs_step {extra : Nat} {s d : State} {h : GenerateKeyABI extra s} {used : Nat}
    (hd : KeygenState h used d) :
    WP isa (.block GenerateKey.deriveArgs) d fun e =>
      KeygenState h used e ∧ KeygenDeriveRegs s e ∧
      Spec.Rsa.bytesAt e.mem (off (randomBase s) Random.oNonce) (s.gpr .x6).toNat =
        Spec.Rsa.bytesAt d.mem (off (randomBase s) Random.oNonce) (s.gpr .x6).toNat := by
  refine WP.mono (keygen_deriveArgs_saved hd.scr hd.sp hd.saved)
    fun e ⟨hdi, hsi, hdx, hcx, h8, h9, h6, h7, hw, _, hargs, hke⟩ => ?_
  have hq : (s.gpr .x6).toNat ≤ 32 := by
    have hl := h.lengths
    unfold Spec.Dsa.lengthsValid at hl
    omega_using [hl]
  exact ⟨hd.of_outgoing hargs (hke.mono (by decide)), ⟨hdi, hsi, hdx, hcx, h8, h9, h6, h7, hw⟩,
    random_outside_bytes hargs (show Random.oNonce + (s.gpr .x6).toNat ≤ 2 ^ 64 by
      unfold Random.oNonce; omega_using [hq]) (Or.inr (show 0 + 8 ≤ Random.oNonce by decide))⟩

theorem keygen_block_nil {a u : State} {tr : List Leak} (e : Exec isa (.block []) a tr u) :
    tr = [] ∧ u = a := by
  cases e with
  | block h => cases h; exact ⟨rfl, rfl⟩

theorem keygen_scalar_of_flag {S : Spec.Dsa.Random.Sample}
    (h : (BitVec.ofNat 64 (VG.Proof.Dsa.Random.sampleStatus S) == 1) = true) : ∃ k, S.scalar = some k := by
  cases hx : S.scalar with
  | some k => exact ⟨k, rfl⟩
  | none =>
    simp only [VG.Proof.Dsa.Random.sampleStatus, hx] at h
    split at h <;> exact absurd h (by decide)

theorem keygen_deriveStatus_eq {extra : Nat} {s t x y : State} {ks kt : Nat}
    (hs : GenerateKeyABI extra s) (ht : GenerateKeyABI extra t)
    (hc : keygenChecked s = true) (hct : keygenChecked t = true)
    (hxs : (keygenDraw s).scalar = some ks) (hxt : (keygenDraw t).scalar = some kt)
    (hstatus : (keygenResult s).status = (keygenResult t).status)
    (hx : Spec.Rsa.bytesAt x.mem (off (randomBase s) Random.oNonce) (s.gpr .x6).toNat =
      Spec.Dsa.encodeBE (s.gpr .x6).toNat ks)
    (hy : Spec.Rsa.bytesAt y.mem (off (randomBase t) Random.oNonce) (t.gpr .x6).toNat =
      Spec.Dsa.encodeBE (t.gpr .x6).toNat kt) :
    keygenDeriveStatus s x = keygenDeriveStatus t y := by
  unfold keygenDeriveStatus
  rw [hx, hy]
  have he := hstatus
  rw [keygen_result_checked hs hc, keygen_result_checked ht hct] at he
  simp only [hxs, hxt] at he
  exact he

theorem keygen_generate_ct (v : Backend) {s t a b : State}
    {hs : GenerateKeyABI v.stack s} {ht : GenerateKeyABI v.stack t}
    (ha : KeygenState hs 0 a) (hb : KeygenState ht 0 b)
    (hQa : word a.mem (randomBase s) Random.oQ = s.gpr .x3 + s.gpr .x5)
    (hQb : word b.mem (randomBase t) Random.oQ = t.gpr .x3 + t.gpr .x5)
    (hc : keygenChecked s = true) (hp : KeygenPublicAgree s t)
    (hstatus : (keygenResult s).status = (keygenResult t).status)
    (htrace : (keygenResult s).trace = (keygenResult t).trace)
    {tsa tsb : List Leak} {u w : State}
    (ea : Exec isa (GenerateKey.generate (keygenDeriveName v) (Generate.deriveChecked v.mul)) a tsa u)
    (eb : Exec isa (GenerateKey.generate (keygenDeriveName v) (Generate.deriveChecked v.mul)) b tsb w) :
    tsa = tsb := by
  have hct : keygenChecked t = true := hp.checked ▸ hc
  have hqs := keygen_q_valid hs hc
  have hqt := keygen_q_valid ht hct
  have hdq : Spec.Dsa.decodeBE (keygenQBytes s) = Spec.Dsa.decodeBE (keygenQBytes t) := by rw [hp.qBytes]
  have hdt : (keygenDraw s).trace = (keygenDraw t).trace := by
    rw [← keygen_draw_trace hs hc, ← keygen_draw_trace ht hct, htrace]
  have hag : (keygenDraw s).scalar.isSome = (keygenDraw t).scalar.isSome ∧
      VG.Proof.Dsa.Random.sampleStatus (keygenDraw s) = VG.Proof.Dsa.Random.sampleStatus (keygenDraw t) := by
    have hh := hdt
    unfold keygenDraw at hh ⊢
    rw [hdq] at hh ⊢
    exact (VG.Proof.Dsa.Random.sample_trace_agree hh).2
  unfold GenerateKey.generate at ea eb
  cases ea with | seq eaP eaI =>
  cases eb with | seq ebP ebI =>
  have hP := (random_prepare_ct _ _ _ _ _ _ ⟨_, keygen_prepare_pre ha hQa, by
    rw [hp.base, hp.regs .x3 (by decide), hp.regs .x5 (by decide), hp.qBytes]
    exact keygen_prepare_pre hb hQb, ha.sp.trans (hp.base.trans hb.sp.symm)⟩ eaP ebP).1
  obtain ⟨hza, ⟨da, hra⟩, hka⟩ := random_post_of_exec (keygen_prepare ha hQa hqs) eaP
  obtain ⟨hzb, ⟨db, hrb⟩, hkb⟩ := random_post_of_exec (keygen_prepare hb hQb hqt) ebP
  cases eaI with
  | iteT hc' _ => simp [eval, State.read, hza] at hc'
  | iteF _ eaS =>
  cases ebI with
  | iteT hc' _ => simp [eval, State.read, hzb] at hc'
  | iteF _ ebS =>
  cases eaS with | seq eaSa eaR2 => cases eaR2 with | seq eaSt eaI2 =>
  cases ebS with | seq ebSa ebR2 => cases ebR2 with | seq ebSt ebI2 =>
  have hS := random_sample_agreement hra hrb hqs hp.base (hp.regs .x7 (by decide))
    (by change s.gpr .x3 + s.gpr .x5 = t.gpr .x3 + t.gpr .x5
        rw [hp.regs .x3 (by decide), hp.regs .x5 (by decide)])
    hp.qBytes
    (by simp only [keygenContextOf, keygenInput, bytesAt_length, hp.args 0 (by decide)])
    (by simpa only [keygenContextOf, List.drop_zero] using hdt) eaSa ebSa
  have hspa : _ := random_post_of_exec (random_sample_encoded hqs hra) eaSa
  have hspb : _ := random_post_of_exec (random_sample_encoded hqt hrb) ebSa
  obtain ⟨_, ra⟩ := hspa.2.2.2.2.2.1
  obtain ⟨_, rb⟩ := hspb.2.2.2.2.2.1
  have hSt := (keygen_storeStatus_ct _ _ _ _ _ _ (by
    dsimp only
    rw [ra.sp, rb.sp]
    exact hp.base) eaSt ebSt).1
  obtain ⟨hda, hdza, -, hna⟩ := random_post_of_exec (keygen_sampled ha hra hka) (.seq eaSa eaSt)
  obtain ⟨hdb, hdzb, -, hnb⟩ := random_post_of_exec (keygen_sampled hb hrb hkb) (.seq ebSa ebSt)
  have hflag (z : State) (q : Nat) (hz : z.gpr .x4 = BitVec.ofNat 64 q - 1) :
      eval (.zero .x .x4) z = some (BitVec.ofNat 64 q == (1 : BitVec 64)) := by
    change some (z.gpr .x4 == (0#64)) = _
    rw [hz]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, BitVec.sub_eq_iff_eq_add, BitVec.zero_add]
  have hfza := hflag _ _ hdza
  have hfzb := hflag _ _ hdzb
  rw [← hag.2] at hfzb
  cases eaI2 with
  | iteF hca eaN =>
    cases ebI2 with
    | iteT hcb _ => simp only [hfza] at hca; simp only [hfzb] at hcb; rw [hca] at hcb; cases hcb
    | iteF _ ebN =>
      rw [(keygen_block_nil eaN).1, (keygen_block_nil ebN).1, hP, hS, hSt]
  | iteT hca eaT =>
    cases ebI2 with
    | iteF hcb _ => simp only [hfza] at hca; simp only [hfzb] at hcb; rw [hca] at hcb; cases hcb
    | iteT hcb ebT =>
      simp only [hfza, Option.some.injEq] at hca
      simp only [hfzb, Option.some.injEq] at hcb
      obtain ⟨ks, hxs⟩ := keygen_scalar_of_flag hca
      obtain ⟨kt, hxt⟩ := keygen_scalar_of_flag (by rw [← hag.2]; exact hcb)
      cases eaT with | seq eaDA eaR3 => cases eaR3 with | seq eaCall eaK =>
      cases ebT with | seq ebDA ebR3 => cases ebR3 with | seq ebCall ebK =>
      have hDA := (keygen_deriveArgs_ct _ _ _ _ _ _ (by
        dsimp only
        rw [hda.sp, hdb.sp]
        exact hp.base) eaDA ebDA).1
      obtain ⟨hea, hrega, hnea⟩ := random_post_of_exec (keygen_deriveArgs_step hda) eaDA
      obtain ⟨heb, hregb, hneb⟩ := random_post_of_exec (keygen_deriveArgs_step hdb) ebDA
      have hst := keygen_deriveStatus_eq hs ht hc hct hxs hxt hstatus ((hnea).trans (hna ks hxs))
        ((hneb).trans (hnb kt hxt))
      have hCall := (keygen_derive_ct v _ _ _ _ _ _
        ⟨s, t, hs, ht, _, _, hea, heb, hrega, hregb, hp, hst, hc, hct⟩ eaCall ebCall).1
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, aw⟩ := hrega
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, bw⟩ := hregb
      obtain ⟨-, -, huca, -⟩ := random_post_of_exec
        (keygen_derive_call v hs hea.sp aw a1 a2 a3 a4 a5 a6 a7 a8 hea.rd hea.wr (keygen_bytes_params hea) hc) eaCall
      obtain ⟨-, -, hucb, -⟩ := random_post_of_exec
        (keygen_derive_call v ht heb.sp bw b1 b2 b3 b4 b5 b6 b7 b8 heb.rd heb.wr (keygen_bytes_params heb) hct) ebCall
      have hK := (keygen_keepStatus_ct _ _ _ _ _ _ (by
        dsimp only
        rw [huca, hucb, hea.sp, heb.sp]
        exact hp.base) eaK ebK).1
      rw [hP, hS, hSt, hDA, hCall, hK]

end VG.Proof.Dsa.AArch64

end

end

/-! # Complete verification of DSA key generation for every AArch64 backend -/

-- Formerly `VerifiedGarbage/Proof/Dsa/AArch64/GenerateKeyConstantTime.lean`, which only this module imported.
section

/-! # Key generation's leak: the domain, its status, its draws used and its trace -/

section
namespace VG.Proof.Dsa.AArch64
open VG VG.AArch64 VG.Proof.Bignum VG.Proof.Bignum.AArch64 VG.Proof.MlKem.AArch64
open VG.Impl.Dsa.AArch64

theorem keygen_finish_public_pre {extra : Nat} {s t : State} {h : GenerateKeyABI extra s} {used : Nat}
    {status : BitVec 64} (hr : KeygenState h used t)
    (hz : word t.mem (randomBase s) Random.oStatus = status) :
    RandomFinishPre (randomFinishPublic s status) t := by
  refine ⟨hr.scr, hr.sp,
    hr.saved (40, s.gpr .x0) (by simp [keygenSavedValues]), ?_,
    hr.saved (56, s.gpr .x2) (by simp [keygenSavedValues]), hz, ?_, (s.gpr .x1).isLt, ?_, ?_⟩
  · change word t.mem (randomBase s) Random.oOutLen = BitVec.ofNat 64 (s.gpr .x1).toNat
    simpa only [Random.oOutLen, ofNat_toNat64] using hr.saved (48, s.gpr .x1) (by simp [keygenSavedValues])
  · change 0 < (s.gpr .x1).toNat
    have hl := h.lengths
    have ho := h.outLength
    unfold Spec.Dsa.lengthsValid at hl
    omega
  · intro j hj
    exact ⟨⟨s.gpr .x0, (s.gpr .x1).toNat⟩, by rw [hr.wr, h.wr]; simp,
      contains_byte _ hj (Nat.le_of_lt (s.gpr .x1).isLt)⟩
  · intro d hd
    exact ((h.stackOut.sub_left (keygen_frame_sub h)).sub_left (Offset.sub_base _ hd)).sep
      (Region.contains_self _ _) (Region.contains_self _ _)

theorem keygen_finish_agreement {extra : Nat} {s t a b : State} {hs : GenerateKeyABI extra s}
    {ht : GenerateKeyABI extra t} {useda usedb : Nat} {status : BitVec 64}
    (ha : KeygenState hs useda a) (hb : KeygenState ht usedb b) (hpub : KeygenPublicAgree s t)
    (hsa : word a.mem (randomBase s) Random.oStatus = status)
    (hsb : word b.mem (randomBase t) Random.oStatus = status)
    {tsa tsb : List Leak} {u w : State}
    (ea : Exec isa RandomSign.finish a tsa u) (eb : Exec isa RandomSign.finish b tsb w) : tsa = tsb := by
  have hpa := keygen_finish_public_pre ha hsa
  have hpb := keygen_finish_public_pre hb hsb
  have he : randomFinishPublic s status = randomFinishPublic t status := by
    unfold randomFinishPublic
    rw [hpub.base, hpub.regs .x0 (by decide), hpub.regs .x1 (by decide), hpub.regs .x2 (by decide)]
  rw [← he] at hpb
  exact (random_finish_ct _ _ _ _ _ _ ⟨_, hpa, hpb, ha.sp.trans (hpub.base.trans hb.sp.symm)⟩ ea eb).1

theorem keygen_alloc_sp (s : State) : (allocated Random.frameBytes s).sp = randomBase s := rfl

theorem keygen_body_ct (v : Backend) {s t : State}
    (hs : GenerateKeyABI v.stack s) (ht : GenerateKeyABI v.stack t) (hp : KeygenPublicAgree s t)
    (hstatus : (keygenResult s).status = (keygenResult t).status)
    (htrace : (keygenResult s).trace = (keygenResult t).trace)
    {tsa tsb : List Leak} {u w : State}
    (ea : Exec isa (GenerateKey.body (keygenCheckName v) (keygenDeriveName v)
      (Generate.checkParameters v.mul) (Generate.deriveChecked v.mul)) (allocated Random.frameBytes s) tsa u)
    (eb : Exec isa (GenerateKey.body (keygenCheckName v) (keygenDeriveName v)
      (Generate.checkParameters v.mul) (Generate.deriveChecked v.mul)) (allocated Random.frameBytes t) tsb w) :
    tsa = tsb := by
  unfold GenerateKey.body at ea eb
  cases ea with | seq eaA eaR => cases eaR with | seq eaCall eaR2 =>
  cases eaR2 with | seq eaT eaR3 => cases eaR3 with | seq eaI eaF =>
  cases eb with | seq ebA ebR => cases ebR with | seq ebCall ebR2 =>
  cases ebR2 with | seq ebT ebR3 => cases ebR3 with | seq ebI ebF =>
  have hA := (keygen_head_ct _ _ _ _ _ _ (by
    dsimp only
    rw [keygen_alloc_sp, keygen_alloc_sp]
    exact hp.base) eaA ebA).1
  obtain ⟨ha, hsta, hQa, a1, a2, a3, a4, a5, a6⟩ := random_post_of_exec (keygen_head hs) eaA
  obtain ⟨hb, hstb, hQb, b1, b2, b3, b4, b5, b6⟩ := random_post_of_exec (keygen_head ht) ebA
  have hCall := (keygen_check_ct v _ _ _ _ _ _
    ⟨s, t, hs, ht, ha, hb, ⟨a1, a2, a3, a4, a5, a6⟩, ⟨b1, b2, b3, b4, b5, b6⟩, hp⟩ eaCall ebCall).1
  obtain ⟨hua, hwa, haxa⟩ := random_post_of_exec (keygen_check_step v ha a1 a2 a3 a4 a5 a6) (.seq eaCall eaT)
  obtain ⟨hub, hwb, haxb⟩ := random_post_of_exec (keygen_check_step v hb b1 b2 b3 b4 b5 b6) (.seq ebCall ebT)
  obtain ⟨-, -, hspa, -⟩ := random_post_of_exec
    (keygen_check_call v hs ha.sp a1 a2 a3 a4 a5 a6 ha.rd ha.wr) eaCall
  obtain ⟨-, -, hspb, -⟩ := random_post_of_exec
    (keygen_check_call v ht hb.sp b1 b2 b3 b4 b5 b6 hb.rd hb.wr) ebCall
  have hT := (keygen_testCheck_ct _ _ _ _ _ _ (by
    dsimp only
    rw [hspa, hspb, ha.sp, hb.sp]
    exact hp.base) eaT ebT).1
  have hct := hp.checked
  cases hcs : keygenChecked s with
  | false =>
    rw [hcs] at haxa hct
    rw [← hct] at haxb
    cases eaI with
    | iteF hc' _ => simp only [eval, State.read, haxa, Option.some.injEq] at hc'; exact absurd hc' (by decide)
    | iteT _ eaN =>
    cases ebI with
    | iteF hc' _ => simp only [eval, State.read, haxb, Option.some.injEq] at hc'; exact absurd hc' (by decide)
    | iteT _ ebN =>
    obtain ⟨hna, rfl⟩ := keygen_block_nil eaN
    obtain ⟨hnb, rfl⟩ := keygen_block_nil ebN
    have hF := keygen_finish_agreement hua hub hp
      (by rw [hwa _ (by decide), hsta]) (by rw [hwb _ (by decide), hstb]) eaF ebF
    rw [hA, hCall, hT, hna, hnb, hF]
  | true =>
    rw [hcs] at haxa hct
    rw [← hct] at haxb
    cases eaI with
    | iteT hc' _ => simp only [eval, State.read, haxa, Option.some.injEq] at hc'; exact absurd hc' (by decide)
    | iteF _ eaG =>
    cases ebI with
    | iteT hc' _ => simp only [eval, State.read, haxb, Option.some.injEq] at hc'; exact absurd hc' (by decide)
    | iteF _ ebG =>
    have hQa' := (hwa _ (by decide)).trans hQa
    have hQb' := (hwb _ (by decide)).trans hQb
    have hG := keygen_generate_ct v hua hub hQa' hQb' hcs hp hstatus htrace eaG ebG
    obtain ⟨hga, hgsa, -⟩ := random_post_of_exec (keygen_generate v hua hQa' hcs) eaG
    obtain ⟨hgb, hgsb, -⟩ := random_post_of_exec (keygen_generate v hub hQb' hct.symm) ebG
    rw [hstatus] at hgsa
    have hF := keygen_finish_agreement hga hgb hp hgsa hgsb eaF ebF
    rw [hA, hCall, hT, hG, hF]

theorem keygen_alloc {extra : Nat} {s : State} (h : GenerateKeyABI extra s) :
    isa.push (.alloc Random.frameBytes) s = some (allocated Random.frameBytes s) := by
  have hl := h.stackLower
  simp only [isa, push, allocated]
  exact ite_eq_left ⟨by decide, by decide, by decide, by unfold Random.frameBytes; omega⟩

theorem keygen_constantTime (v : Backend) :
    ConstantTime isa (Spec.Dsa.generateKeyContract abi (v.stack + 256)).pre
      (Spec.Dsa.generateKeyContract abi (v.stack + 256)).pub
      (GenerateKey.code (keygenCheckName v) (keygenDeriveName v) (Generate.checkParameters v.mul)
        (Generate.deriveChecked v.mul)) := by
  intro s t tsa tsb u w hs ht hpub ea eb
  have hsa := generateKeyABI_of hs
  have hta := generateKeyABI_of ht
  obtain ⟨hp, hstatus, _, htrace⟩ := keygen_public_related hpub
  cases ea with
  | frame hap hab _ =>
    cases eb with
    | frame hbp hbb _ =>
      rw [keygen_alloc hsa, Option.some.injEq] at hap
      rw [keygen_alloc hta, Option.some.injEq] at hbp
      subst hap
      subst hbp
      have hh := keygen_body_ct v hsa hta hp hstatus htrace hab hbb
      simpa only [isa, addrs, List.map_nil, List.nil_append, List.append_nil] using hh

end VG.Proof.Dsa.AArch64
end

end

@[expose] public section
namespace VG.Proof.Dsa.AArch64
open VG VG.AArch64 VG.Impl.Dsa.AArch64

def keygenSatState : State where
  gpr r := match r with
    | .x0 => 0x1000 | .x1 => 424 | .x2 => 0x7000 | .x3 => 0x2000
    | .x4 => 276 | .x5 => 128 | .x6 => 20 | .x7 => 0x5000 | _ => 0
  sp := 0x1000000000000
  mem a := if a = 0x1000000000009 then 0x80 else if a = 0x1000000000011 then 0x24 else 0
  rd := [⟨0x2000, 276⟩, ⟨0x5000, 0⟩, ⟨0x1000000000000, 24⟩]
  wr := [⟨0x1000, 424⟩, ⟨0x7000, 8⟩, ⟨0x8000, 73728⟩]

private theorem sat_arg_0 : stackArg keygenSatState 0 = 0 := by decide +kernel
private theorem sat_arg_1 : stackArg keygenSatState 1 = 32768 := by decide +kernel
private theorem sat_arg_2 : stackArg keygenSatState 2 = 9216 := by decide +kernel

theorem keygen_satisfiable (stack : Nat) (hb : stack < 2 ^ 32) :
    ∃ s, (Spec.Dsa.generateKeyContract abi (stack + 256)).pre s := by
  refine ⟨keygenSatState, ?_⟩
  sig_pre [Spec.Dsa.generateKeyContract, Spec.Dsa.generateKeySig, abi, argRegs, keygenStackArgs]
  sig_and_intros
  all_goals try simp only [sat_arg_0, sat_arg_1, sat_arg_2]
  all_goals first
    | (change stack + 256 ≤ 281474976710656; omega_using [hb])
    | exact Region.disjoint_of_sep (by decide +kernel)
    | decide +kernel
    | (intro a h₁ h₂; simp only [Region.Contains, stackArgAddr, keygenSatState] at h₁ h₂; bv_omega)

theorem keygen_verified (v : Backend) :
    Verified target (GenerateKey.code (keygenCheckName v) (keygenDeriveName v) (Generate.checkParameters v.mul)
        (Generate.deriveChecked v.mul))
      (Spec.Dsa.generateKeyContract abi (v.stack + 256)) :=
  ⟨keygen_correct v, keygen_constantTime v, keygen_satisfiable _ v.stackBound⟩

end VG.Proof.Dsa.AArch64

end

/-!
# DSA on AArch64, without secret residue

The postconditions of `vg_dsa_validate_public_key` and
`vg_dsa_validate_private_key` do not read the memory on return, and that of
`vg_dsa_parameter_search` reads it only within its outputs
(`Ffdh.AArch64.Scrub.bytesAt_of`, `wordsAt_of`; `Scrub.ScrubAllOk`, as
x86-64's `Proof/Dsa/X86_64/Scrub.lean` proves them): each implementation
returns with every register it may leave secret cleared, and its whole stack
zeroed, if it has one (`Impl.Dsa.AArch64.Fn`, with the registers `Fn.clear`;
the parameter search, whose registers differ with its hash functions, with
those its code may write, `Impl.Scrub.AArch64.scrubOf`).
-/

@[expose] public section

namespace VG.Proof.Dsa.AArch64.Scrub

open VG.AArch64 VG.AArch64.Scrub VG.Proof.Ffdh.AArch64.Scrub

theorem validatePublicKeyOk (stack : Nat) :
    ScrubAllOk (Spec.Dsa.validatePublicKeyContract abi stack) stack
      (Spec.Dsa.validatePublicKeySig.retBits abi.ptrBits) :=
  scrubAllOk_any (sig := Spec.Dsa.validatePublicKeySig) (Nat.le_of_ble_eq_true rfl) fun
    | [_, _, _, _, _, _], _, _, _, _, _, _, h => h

theorem validatePrivateKeyOk (stack : Nat) :
    ScrubAllOk (Spec.Dsa.validatePrivateKeyContract abi stack) stack
      (Spec.Dsa.validatePrivateKeySig.retBits abi.ptrBits) :=
  scrubAllOk_any (sig := Spec.Dsa.validatePrivateKeySig) (Nat.le_of_ble_eq_true rfl) fun
    | [_, _, _, _, _, _], _, _, _, _, _, _, h => h

theorem parameterSearchOk (stack : Nat) :
    ScrubAllOk (Proof.Dsa.parameterSearchAskedContract abi stack) stack
      (Spec.Dsa.parameterSearchSig.retBits abi.ptrBits) :=
  scrubAllOk_any (sig := Spec.Dsa.parameterSearchSig) (Nat.le_of_ble_eq_true rfl) fun
    | [out, outLen, _, _, _, _, _, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.Dsa.parameterSearchSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Mem → BitVec (Spec.Dsa.parameterSearchSig.retBits abi.ptrBits) → Prop) [_, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec (Spec.Dsa.parameterSearchSig.retBits abi.ptrBits) → Prop) [_, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      have e : ∀ X, X = outLen.toNat → Spec.Rsa.bytesAt m₂ out X = Spec.Rsa.bytesAt m₁ out X :=
        fun X hX => hX ▸ bytesAt_of hb.1
      rw [e _ ?hX, wordsAt_of hb.2.1, wordsAt_of hb.2.2.2.2]
      · exact h
      · exact toNat_sw outLen

/-! ## With arguments on the stack -/

theorem verifyPrevalidatedOk (stack : Nat) :
    ScrubAllOk (Spec.Dsa.verifyPrevalidatedContract abi stack) stack (Spec.Dsa.verifySig.retBits abi.ptrBits) :=
  scrubAllOk_args_any (sig := Spec.Dsa.verifySig) fun
    | [_, _, _, _, _, _, _, _, _, _], _, _, _, _, _, _, h => h

theorem deriveKeyOk (stack : Nat) :
    ScrubAllOk (Spec.Dsa.deriveKeyContract abi stack) stack (Spec.Dsa.deriveKeySig.retBits abi.ptrBits) :=
  scrubAllOk_args_any (sig := Spec.Dsa.deriveKeySig) fun
    | [out, outLen, _, _, _, _, _, _, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.Dsa.deriveKeySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Mem → BitVec (Spec.Dsa.deriveKeySig.retBits abi.ptrBits) → Prop) [_, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec (Spec.Dsa.deriveKeySig.retBits abi.ptrBits) → Prop) [_, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      have e : ∀ X, X = outLen.toNat → Spec.Rsa.bytesAt m₂ out X = Spec.Rsa.bytesAt m₁ out X :=
        fun X hX => hX ▸ bytesAt_of hb.1
      rw [e _ ?hX]
      · exact h
      · exact toNat_sw outLen

theorem generateKeyOk (stack : Nat) :
    ScrubAllOk (Spec.Dsa.generateKeyContract abi stack) stack (Spec.Dsa.generateKeySig.retBits abi.ptrBits) :=
  scrubAllOk_args_any (sig := Spec.Dsa.generateKeySig) fun
    | [out, outLen, _, _, _, _, _, _, _, _, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.Dsa.generateKeySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Mem → BitVec (Spec.Dsa.generateKeySig.retBits abi.ptrBits) → Prop) [_, _, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec (Spec.Dsa.generateKeySig.retBits abi.ptrBits) → Prop) [_, _, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      have e : ∀ X, X = outLen.toNat → Spec.Rsa.bytesAt m₂ out X = Spec.Rsa.bytesAt m₁ out X :=
        fun X hX => hX ▸ bytesAt_of hb.1
      rw [e _ ?hX, wordsAt_of hb.2.1]
      · exact h
      · exact toNat_sw outLen

theorem randomSignPrevalidatedOk (stack : Nat) :
    ScrubAllOk (Spec.Dsa.randomSignPrevalidatedContract abi stack) stack (Spec.Dsa.randomSignSig.retBits abi.ptrBits) :=
  scrubAllOk_args_any (sig := Spec.Dsa.randomSignSig) fun
    | [out, outLen, _, _, _, _, _, _, _, _, _, _, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.Dsa.randomSignSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Mem → BitVec (Spec.Dsa.randomSignSig.retBits abi.ptrBits) → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec (Spec.Dsa.randomSignSig.retBits abi.ptrBits) → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      have e : ∀ X, X = outLen.toNat → Spec.Rsa.bytesAt m₂ out X = Spec.Rsa.bytesAt m₁ out X :=
        fun X hX => hX ▸ bytesAt_of hb.1
      rw [e _ ?hX, wordsAt_of hb.2.1]
      · exact h
      · exact toNat_sw outLen

/-! ## The functions, as emitted

Each function with its cleanup (`Impl.Dsa.AArch64.Fn`), over an arithmetic
backend `v`: it meets its contract in constant time and returns without
secret residue (`VerifiedScrubbed`), which is what its registration binds.
What the cleanup needs of the code (`Scrub.scrubSide`) is the backend's
(`Backend.validateScrub` and the others), proved where it is defined. -/

open VG.Proof.Dsa.AArch64 (Backend prevalidatedSignerName keygenCheckName keygenDeriveName)

theorem randomSignPrevalidated.body (v : Backend) :
    VerifiedScrubbed target (Impl.Dsa.AArch64.Fn.randomSignPrevalidated.body (prevalidatedSignerName v) v.mul v.stack)
      (Spec.Dsa.randomSignPrevalidatedContract abi (v.stack + 256)) 32 :=
  verifiedScrubbedAllC (api := Spec.Dsa.randomSignPrevalidatedApi)
    { code := Impl.Dsa.AArch64.RandomSign.code (prevalidatedSignerName v) (Impl.Dsa.AArch64.PrevalidatedSign.sign v.mul)
      verified := Proof.Dsa.AArch64.random_sign_prevalidated_verified v } _
    (randomSignPrevalidatedOk _) v.randomSignScrub

/-- `vg_dsa_random_sign_prevalidated`. -/
theorem randomSignPrevalidated (v : Backend) :
    VerifiedScrubbed target (Impl.Dsa.AArch64.Fn.randomSignPrevalidated (prevalidatedSignerName v) v.mul v.stack)
      (Spec.Dsa.randomSignPrevalidatedContract abi (v.stack + 256 + 16 * 3 + 64)) 32 :=
  framedArgs_recorded (d := 3) (Proof.Dsa.randomSignPrevalidated_local _) (randomSignPrevalidated.body v)
    (recordable_scrubAllC v.randomSignScrub (fun h => absurd h (Nat.succ_ne_zero _)))
    (by
      have h := random_sign_prevalidated_satisfiable (v.stack + 16 * 3 + 64) (by have := lt_of_scrubSide v.randomSignScrub; omega)
      rwa [Nat.add_right_comm, Nat.add_right_comm v.stack] at h) rfl

theorem validatePrivateKey.body (v : Backend) :
    VerifiedScrubbed target (Impl.Dsa.AArch64.Fn.validatePrivateKey.body v.mul v.stack)
      (Spec.Dsa.validatePrivateKeyContract abi (v.stack)) 32 :=
  verifiedScrubbedAllC (api := Spec.Dsa.validatePrivateKeyApi)
    { code := Impl.Dsa.AArch64.PrevalidatedSign.validate v.mul
      verified := v.validatePrivateVerified } _
    (validatePrivateKeyOk _) v.validatePrivateScrub

/-- `vg_dsa_validate_private_key`. -/
theorem validatePrivateKey (v : Backend) :
    VerifiedScrubbed target (Impl.Dsa.AArch64.Fn.validatePrivateKey v.mul v.stack)
      (Spec.Dsa.validatePrivateKeyContract abi (v.stack + 16 * 3 + 16)) 32 :=
  framed_recorded (d := 3) .abi .abi (Proof.Dsa.validatePrivateKey_local _) (validatePrivateKey.body v)
    (recordable_scrubAllC v.validatePrivateScrub (fun _ => tablesCall_of_noIcall v.validatePrivateNoIcall)) (by decide)
    (sat_regsOf [0, 424, 128, 20, 0, 2048] (by decide)
      (by have := lt_of_scrubSide v.validatePrivateScrub; omega) (by decide +kernel) ⟨.inl ⟨rfl, rfl⟩, rfl, Nat.le_refl _⟩)

theorem validatePublicKey.body (v : Backend) :
    VerifiedScrubbed target (Impl.Dsa.AArch64.Fn.validatePublicKey.body v.mul v.stack)
      (Spec.Dsa.validatePublicKeyContract abi (v.stack)) 32 :=
  verifiedScrubbedAllC (api := Spec.Dsa.validatePublicKeyApi)
    { code := Impl.Dsa.AArch64.Prevalidated.validate v.mul
      verified := v.validateVerified } _
    (validatePublicKeyOk _) v.validateScrub

/-- `vg_dsa_validate_public_key`. -/
theorem validatePublicKey (v : Backend) :
    VerifiedScrubbed target (Impl.Dsa.AArch64.Fn.validatePublicKey v.mul v.stack)
      (Spec.Dsa.validatePublicKeyContract abi (v.stack + 16 * 3 + 16)) 32 :=
  framed_recorded (d := 3) .abi .abi (Proof.Dsa.validatePublicKey_local _) (validatePublicKey.body v)
    (recordable_scrubAllC v.validateScrub (fun _ => tablesCall_of_noIcall v.validateNoIcall)) (by decide)
    (sat_regsOf [0, 404, 128, 20, 0, 2048] (by decide)
      (by have := lt_of_scrubSide v.validateScrub; omega) (by decide +kernel) ⟨.inl ⟨rfl, rfl⟩, rfl, Nat.le_refl _⟩)

theorem verifyPrevalidated.body (v : Backend) :
    VerifiedScrubbed target (Impl.Dsa.AArch64.Fn.verifyPrevalidated.body v.mul v.stack)
      (Spec.Dsa.verifyPrevalidatedContract abi (v.stack)) 32 :=
  verifiedScrubbedAllC (api := Spec.Dsa.verifyPrevalidatedApi)
    { code := Impl.Dsa.AArch64.Prevalidated.verify v.mul
      verified := v.prevalidatedVerified } _
    (verifyPrevalidatedOk _) v.prevalidatedScrub

/-- `vg_dsa_verify_prevalidated`. -/
theorem verifyPrevalidated (v : Backend) :
    VerifiedScrubbed target (Impl.Dsa.AArch64.Fn.verifyPrevalidated v.mul v.stack)
      (Spec.Dsa.verifyPrevalidatedContract abi (v.stack + 16 * 3 + 16)) 32 :=
  ownRecorded (d := 3) .abi (Proof.Dsa.verifyPrevalidated_local _) (verifyPrevalidated.body v)
    (recordable_scrubAllC v.prevalidatedScrub (fun _ => tablesCall_of_noIcall v.prevalidatedNoIcall)) v.prevalidatedPlain
    (sat_argsOf (m := fun a => validatedSatKey[(a - 0x10000000000).toNat]?.getD 0) [0, 404, 128, 20, 0, 40, 0, 0, 0, 2048]
      (by have := lt_of_scrubSide v.prevalidatedScrub; omega) (by decide) (by decide +kernel)
      ⟨.inl ⟨rfl, rfl⟩, rfl, rfl, Nat.le_of_ble_eq_true rfl, by
        refine Eq.trans (congrArg _ ?_) validatedSatKey_valid
        decide +kernel⟩)

theorem generateKey.body (v : Backend) :
    VerifiedScrubbed target (Impl.Dsa.AArch64.Fn.generateKey.body (keygenCheckName v) (keygenDeriveName v) v.mul v.stack)
      (Spec.Dsa.generateKeyContract abi (v.stack + 256)) 32 :=
  verifiedScrubbedAllC (api := Spec.Dsa.generateKeyApi)
    { code := Impl.Dsa.AArch64.GenerateKey.code (keygenCheckName v) (keygenDeriveName v)
        (Impl.Dsa.AArch64.Generate.checkParameters v.mul) (Impl.Dsa.AArch64.Generate.deriveChecked v.mul)
      verified := Proof.Dsa.AArch64.keygen_verified v } _
    (generateKeyOk _) v.generateKeyScrub

/-- `vg_dsa_generate_key`. -/
theorem generateKey (v : Backend) :
    VerifiedScrubbed target (Impl.Dsa.AArch64.Fn.generateKey (keygenCheckName v) (keygenDeriveName v) v.mul v.stack)
      (Spec.Dsa.generateKeyContract abi (v.stack + 256 + 16 * 3 + 48)) 32 :=
  framedArgs_recorded (d := 3) (Proof.Dsa.generateKey_local _) (generateKey.body v)
    (recordable_scrubAllC v.generateKeyScrub (fun h => absurd h (Nat.succ_ne_zero _)))
    (by
      have h := keygen_satisfiable (v.stack + 16 * 3 + 48) (by have := lt_of_scrubSide v.generateKeyScrub; omega)
      rwa [Nat.add_right_comm, Nat.add_right_comm v.stack] at h) rfl

theorem deriveKey.body (v : Backend) :
    VerifiedScrubbed target (Impl.Dsa.AArch64.Fn.deriveKey.body v.mul v.stack)
      (Spec.Dsa.deriveKeyContract abi (v.stack)) 32 :=
  verifiedScrubbedAllC (api := Spec.Dsa.deriveKeyApi)
    { code := Impl.Dsa.AArch64.Generate.deriveKey v.mul
      verified := v.deriveVerified } _
    (deriveKeyOk _) v.deriveScrub

/-- `vg_dsa_derive_key`. -/
theorem deriveKey (v : Backend) :
    VerifiedScrubbed target (Impl.Dsa.AArch64.Fn.deriveKey v.mul v.stack)
      (Spec.Dsa.deriveKeyContract abi (v.stack + 16 * 3 + 16)) 32 :=
  ownRecorded (d := 3) .abi (Proof.Dsa.deriveKey_local _) (deriveKey.body v)
    (recordable_scrubAllC v.deriveScrub (fun _ => tablesCall_of_noIcall v.deriveNoIcall)) v.derivePlain
    (sat_argsOf (m := fun _ => 0) [0, 424, 0, 276, 128, 0, 20, 0, 2048]
      (by have := lt_of_scrubSide v.deriveScrub; omega) (by decide) (by decide +kernel)
      ⟨.inl ⟨rfl, rfl⟩, rfl, rfl, Nat.le_of_ble_eq_true rfl⟩)

/-! ## `vg_dsa_parameter_search`, as emitted

What the cleanup needs of the search's code, a property of every instruction
and the depth of the stack, is evaluated once, with holes where the hash
functions, the generator stages and the tests are (`Code.fillN`); theirs are
the facts their records carry (`MdHash.side`, `RoundImpl.side`). -/

open VG.Proof.MillerRabin.AArch64 (RoundImpl)

/-- Hole `k` (`Code.holeIx`). -/
def hole : Nat → Prog isa
  | 0 => .block []
  | k + 1 => .seq (.block []) (hole k)

/-- `G` with its streaming functions as the holes `k`, `k + 1` and `k + 2`. -/
def holeHash (G : Impl.Pbkdf2.Md.AArch64.Hash) (k : Nat) : Impl.Pbkdf2.Md.AArch64.Hash :=
  { G with initN := "", initC := hole k, updN := "", updC := hole (k + 1), finN := "", finC := hole (k + 2) }

/-- The generator stages as the holes 6 to 8. -/
def holeGen (pLen : Nat) : Prog isa :=
  .call "" (hole (if pLen = 128 then 6 else if pLen = 256 then 7 else 8))

/-- The tests as the holes 9 to 13. -/
def holePrime (bits : Nat) : Prog isa :=
  .call "" (hole (if bits = 160 then 9 else if bits = 256 then 10 else if bits = 1024 then 11 else
    if bits = 2048 then 12 else 13))

/-- What fills the holes of the search. -/
def fills (G1 G256 : Impl.Pbkdf2.Md.AArch64.Hash) (gen prime : Nat → Prog isa) : List (Prog isa) :=
  [.call G1.initN G1.initC, .call G1.updN G1.updC, .call G1.finN G1.finC,
   .call G256.initN G256.initC, .call G256.updN G256.updC, .call G256.finN G256.finC,
   gen 128, gen 256, gen 384, prime 160, prime 256, prime 1024, prime 2048, prime 3072]

private theorem le18 {d : Nat} (h : 16 * d ≤ 288) : d ≤ 18 := by omega

/-! ## The search, its hash functions called by their addresses -/

section Via
open VG.Proof.Sha3.AArch64 (Via)
open VG.Impl.Dsa.AArch64.Generation
open VG.Impl.Pbkdf2.Md.AArch64 (Hash)

variable {G1 G256 : Hash} {gen prime : Nat → Prog isa}

private abbrev addrsV (G1 G256 : Hash) : List String := Impl.Dsa.AArch64.Fn.searchAddrs G1 G256

private theorem via_call {L : List String} {d : Nat} (k : Nat) {o : Nat} {n : String} {b : Prog isa} (h : L[k]? = some n)
    (ho : o = d + 8 * k) : Via L d (.call n b) (Impl.Sha3.AArch64.callAs true o n b) := by
  subst ho; exact .byAddr h

private theorem via_label1 : Via (addrsV G1 G256) 496 (hashAt G1 false addr1) (hashAt G1 true addr1) :=
  .seq .refl (.seq (via_call 0 rfl rfl) (.seq .refl (.seq (via_call 1 rfl rfl) (.seq .refl (via_call 2 rfl rfl)))))

private theorem via_label256 : Via (addrsV G1 G256) 496 (hashAt G256 false addr256) (hashAt G256 true addr256) :=
  .seq .refl (.seq (via_call 3 rfl rfl) (.seq .refl (.seq (via_call 4 rfl rfl) (.seq .refl (via_call 5 rfl rfl)))))

private theorem via_hashes {G : Hash} {a : Nat} (h : Via (addrsV G1 G256) 496 (hashAt G false 0) (hashAt G true a))
    (pLen qLen : Nat) : Via (addrsV G1 G256) 496 (pConstruct G pLen qLen) (pConstruct G pLen qLen true a) :=
  .seq (.seq (.seq .refl (.loop (.seq (.seq (.seq .refl (.seq .refl h)) .refl) .refl))) .refl) .refl

private theorem via_attempt (pLen qLen : Nat) :
    Via (addrsV G1 G256) 496 (pAttempt G1 G256 prime pLen qLen) (pAttempt G1 G256 prime pLen qLen true) := by
  refine .seq .refl (.seq (.seq ?_ .refl) .refl)
  by_cases h : qLen = 20
  · simp only [h, ↓reduceIte]
    exact via_hashes via_label1 _ _
  · simp only [h, ↓reduceIte]
    exact via_hashes via_label256 _ _

private theorem via_search (pLen qLen : Nat) :
    Via (addrsV G1 G256) 496 (Refill.search G1 G256 gen prime pLen qLen) (Refill.search G1 G256 gen prime pLen qLen true) :=
  .seq .refl (.seq (.loop (.seq .refl (.seq (.ite .refl (.seq .refl (.ite .refl (.seq .refl (.seq
    (.seq (.seq .refl (.seq (.seq (.seq .refl (.ite via_label1 via_label256)) .refl) .refl))
      (.seq .refl (.ite (.seq (.seq .refl (.seq .refl (.loop (.seq (via_attempt pLen qLen) .refl)))) .refl) .refl)))
    .refl))))) .refl))) .refl)

private theorem via_code : Via (addrsV G1 G256) 0
    (Impl.Frame.AArch64.framed (Impl.Dsa.AArch64.Generation.code G1 G256 gen prime))
    (Impl.Frame.AArch64.framed (Impl.Dsa.AArch64.Generation.code G1 G256 gen prime true)) :=
  .frame (.seq .refl <| .frame (.seq .refl (.seq .refl (.seq (.seq .refl (.ite (via_search _ _) (.seq .refl (.ite (via_search _ _) (via_search _ _)))))
    .refl))))

end Via

/-! ## The contract reads the memory only within the buffers -/

private theorem state_of {m₁ m₂ : Mem} {p : Addr} (h : Spec.Rsa.wordsAt m₂ p 4 = Spec.Rsa.wordsAt m₁ p 4) :
    m₂.readW p 64 = m₁.readW p 64 ∧ m₂.readW (p + 8) 64 = m₁.readW (p + 8) 64 ∧
      m₂.readW (p + 16) 64 = m₁.readW (p + 16) 64 := by
  simp only [Spec.Rsa.wordsAt, List.range, List.range.loop, List.map_cons, List.map_nil, List.cons.injEq,
    Nat.mul_zero, BitVec.add_zero] at h
  exact ⟨by simpa using h.1, h.2.1, h.2.2.1⟩

/-- The contract's parts. -/
private def sPre : Curry (Spec.Dsa.parameterSearchSig.words abi.ptrBits) (Mem → Prop) :=
  fun _out outLen _used _rand randLen _scratch scratchLen state m =>
    let pLen := (m.readW (state + 8) 64).toNat
    Spec.Dsa.generationPLenValid pLen ∧ outLen.toNat = 2 * pLen + Spec.Dsa.generationQLen pLen ∧
      Spec.Dsa.generationScratchWords pLen ≤ scratchLen.toNat ∧ (m.readW state 64).toNat ≤ Spec.Dsa.parameterSeeds ∧
      m.readW (state + 16) 64 = BitVec.ofNat 64 (Spec.Dsa.parameterEntropy pLen) ∧
      randLen.toNat ≤ Spec.Dsa.parameterEntropy pLen

private def sPost : Spec.Dsa.parameterSearchSig.Post abi.ptrBits :=
  fun out outLen used rand randLen _scratch _scratchLen state m m' r =>
    let pLen := (m.readW (state + 8) 64).toNat
    let result := Spec.Dsa.parameterSearch pLen (m.readW state 64).toNat (Spec.Rsa.bytesAt m rand randLen.toNat)
    r.toNat = result.status ∧
    Spec.Rsa.bytesAt m' out outLen.toNat =
      (match result.outcome with
        | .accepted a => Spec.Dsa.encodeParams pLen (Spec.Dsa.generationQLen pLen) a
        | _ => List.replicate outLen.toNat 0) ∧
    Spec.Rsa.wordsAt m' used 1 = [BitVec.ofNat 64 result.used] ∧
    ∃ requested, Spec.Rsa.wordsAt m' state 4 = [BitVec.ofNat 64 result.remaining, BitVec.ofNat 64 pLen,
      BitVec.ofNat 64 (Spec.Dsa.parameterEntropy pLen), BitVec.ofNat 64 requested] ∧
      VG.Proof.Dsa.Generation.Asked pLen result requested

private def sLeak : Curry (Spec.Dsa.parameterSearchSig.words abi.ptrBits) (Mem → List Nat) :=
  fun _out _outLen _used rand randLen _scratch _scratchLen state m =>
    (Spec.Rsa.wordsAt m state 4).map (·.toNat) ++ (Spec.Rsa.bytesAt m rand randLen.toNat).map (·.toNat)

private theorem asked_eq (stack : Nat) : Proof.Dsa.parameterSearchAskedContract abi stack =
    Spec.Dsa.parameterSearchSig.contract abi sPre sPost true stack (some sLeak) := rfl

private theorem asked_eqF (f : String) (fs : List String) (stack : Nat) :
    Proof.Dsa.parameterSearchAskedContract (abi.withFns (f :: fs)) stack =
      Spec.Dsa.parameterSearchSig.contract (abi.withFns (f :: fs)) sPre sPost true stack (some sLeak) := rfl

private theorem searchSat : ∃ s, (Spec.Dsa.parameterSearchSig.contract abi sPre sPost true
    (800 + Impl.Sha3.AArch64.frameDS 6 0) (some sLeak)).pre s := Generation.Refill.refill_satisfiable (.inr (.inr (.inl rfl)))

private theorem searchPre_local : ∀ (vs : List (BitVec 64)) (m₁ m₂ : Mem), vs.length = (Spec.Dsa.parameterSearchSig.words abi.ptrBits).length →
    (∀ b ∈ Sig.bufs Spec.Dsa.parameterSearchSig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) → Curry.apply (Spec.Dsa.parameterSearchSig.words abi.ptrBits) sPre vs m₁ → Curry.apply (Spec.Dsa.parameterSearchSig.words abi.ptrBits) sPre vs m₂
  | [_, _, _, _, _, _, _, _], m₁, m₂, _, hb, h => by
    simp only [Spec.Dsa.parameterSearchSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, Elem.size] at hb
    obtain ⟨e₁, e₂, e₃⟩ := state_of (wordsAt_of (n := 4) hb.2.2.2.2)
    change @Curry.apply (Mem → Prop) [_, _, _, _, _, _, _, _] sPre _ m₁ at h
    change @Curry.apply (Mem → Prop) [_, _, _, _, _, _, _, _] sPre _ m₂
    dsimp only [Curry.apply, ArgWord.ofRaw, sPre] at h ⊢
    rw [e₁, e₂, e₃]
    exact h

private theorem searchPost_local : ∀ (vs : List (BitVec 64)) (m₁ m₂ m' : Mem) x, vs.length = (Spec.Dsa.parameterSearchSig.words abi.ptrBits).length →
    (∀ b ∈ Sig.bufs Spec.Dsa.parameterSearchSig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) → Curry.apply (Spec.Dsa.parameterSearchSig.words abi.ptrBits) sPost vs m₁ m' x → Curry.apply (Spec.Dsa.parameterSearchSig.words abi.ptrBits) sPost vs m₂ m' x
  | [_, _, _, rand, randLen, _, _, _], m₁, m₂, _, _, _, hb, h => by
    simp only [Spec.Dsa.parameterSearchSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, Elem.size] at hb
    obtain ⟨e₁, e₂, -⟩ := state_of (wordsAt_of (n := 4) hb.2.2.2.2)
    have e : ∀ X, X = randLen.toNat → Spec.Rsa.bytesAt m₂ rand X = Spec.Rsa.bytesAt m₁ rand X :=
      fun X hX => hX ▸ bytesAt_of hb.2.2.1
    change @Curry.apply (Mem → Mem → BitVec (Spec.Dsa.parameterSearchSig.retBits abi.ptrBits) → Prop) [_, _, _, _, _, _, _, _] sPost _ m₁ _ _ at h
    change @Curry.apply (Mem → Mem → BitVec (Spec.Dsa.parameterSearchSig.retBits abi.ptrBits) → Prop) [_, _, _, _, _, _, _, _] sPost _ m₂ _ _
    dsimp only [Curry.apply, ArgWord.ofRaw, sPost] at h ⊢
    rw [e₁, e₂, e _ (toNat_sw randLen)]
    exact h

private theorem searchPostOut_local : ∀ (vs : List (BitVec 64)) (m m₁ m₂ : Mem) x, vs.length = (Spec.Dsa.parameterSearchSig.words abi.ptrBits).length →
    (Sig.bufs Spec.Dsa.parameterSearchSig.params vs).Pairwise (fun a b => (a.2 || b.2) → a.1.Disjoint b.1) →
    (∀ b ∈ Sig.bufs Spec.Dsa.parameterSearchSig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) → Curry.apply (Spec.Dsa.parameterSearchSig.words abi.ptrBits) sPost vs m m₁ x → Curry.apply (Spec.Dsa.parameterSearchSig.words abi.ptrBits) sPost vs m m₂ x
  | [out, outLen, _, _, _, _, _, _], m, m₁, m₂, _, _, _, hb, h => by
    simp only [Spec.Dsa.parameterSearchSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, Elem.size] at hb
    have e : ∀ X, X = outLen.toNat → Spec.Rsa.bytesAt m₂ out X = Spec.Rsa.bytesAt m₁ out X :=
      fun X hX => hX ▸ bytesAt_of hb.1
    change @Curry.apply (Mem → Mem → BitVec (Spec.Dsa.parameterSearchSig.retBits abi.ptrBits) → Prop) [_, _, _, _, _, _, _, _] sPost _ _ m₁ _ at h
    change @Curry.apply (Mem → Mem → BitVec (Spec.Dsa.parameterSearchSig.retBits abi.ptrBits) → Prop) [_, _, _, _, _, _, _, _] sPost _ _ m₂ _
    dsimp only [Curry.apply, ArgWord.ofRaw, sPost] at h ⊢
    rw [e _ (toNat_sw outLen), wordsAt_of hb.2.1, wordsAt_of hb.2.2.2.2]
    exact h

private theorem searchLeak_local : Sig.LeakLocal abi.ptrBits Spec.Dsa.parameterSearchSig (some sLeak)
  | [_, _, _, rand, randLen, _, _, _], m₁, m₂, _, hb => by
    simp only [Spec.Dsa.parameterSearchSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, Elem.size] at hb
    have e : ∀ X, X = randLen.toNat → Spec.Rsa.bytesAt m₂ rand X = Spec.Rsa.bytesAt m₁ rand X :=
      fun X hX => hX ▸ bytesAt_of hb.2.2.1
    change @Curry.apply (Mem → List Nat) [_, _, _, _, _, _, _, _] sLeak _ m₁ = @Curry.apply (Mem → List Nat) [_, _, _, _, _, _, _, _] sLeak _ m₂
    dsimp only [Curry.apply, ArgWord.ofRaw, sLeak]
    rw [e _ (toNat_sw randLen), wordsAt_of (n := 4) hb.2.2.2.2]

/-- `vg_dsa_parameter_search` as emitted, with the hash functions `p` and the
arithmetic of the round's implementation `v`, cleanup included. -/
theorem parameterSearch_asked (p : Generation.Refill.Hashes) (v : RoundImpl) :
    VerifiedScrubbed target
      (Impl.Dsa.AArch64.Fn.parameterSearch p.sha1.H p.sha256.H v.suffix v.mont.mm v.roundMont.mm)
      (Proof.Dsa.parameterSearchAskedContract (abi.withFns (Impl.Dsa.AArch64.Fn.searchAddrs p.sha1.H p.sha256.H)) (864 + 16 * 3 + 16)) 32 := by
  obtain ⟨hs, hd⟩ := side_depth_of_fillN (p := fun i => !i.writesDit)
    (c := Impl.Dsa.AArch64.Generation.code p.sha1.H p.sha256.H (Impl.Dsa.AArch64.Fn.generator v.suffix v.mont.mm)
      (Impl.Dsa.AArch64.Fn.probablePrime v.suffix v.mont.mm v.roundMont.mm))
    (e := Impl.Dsa.AArch64.Generation.code (holeHash p.sha1.H 0) (holeHash p.sha256.H 3) holeGen holePrime)
    (bs := fills p.sha1.H p.sha256.H (Impl.Dsa.AArch64.Fn.generator v.suffix v.mont.mm)
      (Impl.Dsa.AArch64.Fn.probablePrime v.suffix v.mont.mm v.roundMont.mm))
    (ds := [1, 1, 1, 1, 1, 1, 18, 18, 18, 18, 18, 18, 18, 18]) (d := 48)
    (by kernel_rfl)
    (by
      intro b hb
      simp only [fills, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [p.sha1.side.init, p.sha1.side.upd, p.sha1.side.fin, p.sha256.side.init, p.sha256.side.upd,
        p.sha256.side.fin, Generator.code_side v (.inl rfl), Generator.code_side v (.inr (.inl rfl)),
        Generator.code_side v (.inr (.inr rfl)), ProbablePrime.testCode_side v (.inl rfl),
        ProbablePrime.testCode_side v (.inr (.inl rfl)), ProbablePrime.testCode_side v (.inr (.inr (.inl rfl))),
        ProbablePrime.testCode_side v (.inr (.inr (.inr (.inl rfl)))),
        ProbablePrime.testCode_side v (.inr (.inr (.inr (.inr rfl))))])
    (.cons p.sha1.ok.stream.initDepth (.cons p.sha1.ok.stream.updDepth (.cons p.sha1.ok.stream.finDepth
      (.cons p.sha256.ok.stream.initDepth (.cons p.sha256.ok.stream.updDepth (.cons p.sha256.ok.stream.finDepth
      (.cons (le18 (Generator.code_depth v 128)) (.cons (le18 (Generator.code_depth v 256))
      (.cons (le18 (Generator.code_depth v 384)) (.cons (le18 (ProbablePrime.testCode_depth v 160))
      (.cons (le18 (ProbablePrime.testCode_depth v 256)) (.cons (le18 (ProbablePrime.testCode_depth v 1024))
      (.cons (le18 (ProbablePrime.testCode_depth v 2048)) (.cons (le18 (ProbablePrime.testCode_depth v 3072))
      .nil))))))))))))))
    (by kernel_rfl) (Nat.le_of_ble_eq_true (by kernel_rfl))
  have hv : Verified target (Impl.Frame.AArch64.framed (Impl.Dsa.AArch64.Generation.code p.sha1.H p.sha256.H
      (Impl.Dsa.AArch64.Fn.generator v.suffix v.mont.mm) (Impl.Dsa.AArch64.Fn.probablePrime v.suffix v.mont.mm v.roundMont.mm)))
      (Spec.Dsa.parameterSearchSig.contract abi sPre sPost true 800 (some sLeak)) :=
    Verified.framedL (stack := 784) .abi (Proof.Dsa.parameterSearchAsked_local _)
      (Generation.Refill.backend_verified p.sha1 p.sha256 v p.h1 p.h256) (by decide)
      (Generation.Refill.refill_satisfiable (.inr (.inl rfl)))
  replace hs := (Scrub.sideAll_framed _).trans hs
  have hvia := via_code (G1 := p.sha1.H) (G256 := p.sha256.H)
    (gen := Impl.Dsa.AArch64.Fn.generator v.suffix v.mont.mm)
    (prime := Impl.Dsa.AArch64.Fn.probablePrime v.suffix v.mont.mm v.roundMont.mm)
  have hd' : 16 * (Impl.Frame.AArch64.framed (Impl.Dsa.AArch64.Generation.code p.sha1.H p.sha256.H
      (Impl.Dsa.AArch64.Fn.generator v.suffix v.mont.mm)
      (Impl.Dsa.AArch64.Fn.probablePrime v.suffix v.mont.mm v.roundMont.mm))).aarch64Depth ≤ 800 := by
    rw [depth_framed]
    exact Nat.le_trans (Nat.mul_le_mul_left 16 (Nat.add_le_add_right hd 1)) (by decide)
  have hr := Proof.Sha3.AArch64.Verified.via (Proof.Sha3.AArch64.Verified.dL_nil hv) hvia
    (Proof.Sha3.AArch64.okI_of_sideAll hs) (by show _ + 8 * 6 ≤ _; omega)
    (let ⟨s, h⟩ := searchSat
     ⟨_, Proof.Sha3.AArch64.f_bodyPre0 (S := Impl.Dsa.AArch64.Fn.searchAddrs p.sha1.H p.sha256.H) (R := []) (stack := 800)
       (by simp) (by decide) rfl (by show Impl.Sha3.AArch64.frameDS 6 0 < 4096; decide) searchPre_local (s := s) h⟩)
  have he := Proof.Sha3.AArch64.Verified.entry0 (name := "vg_dsa_parameter_search_core" ++ v.suffix)
    (R := []) (S := Impl.Dsa.AArch64.Fn.searchAddrs p.sha1.H p.sha256.H) (stack := 800) rfl (by simp) hr (by decide) rfl
    (by show Impl.Sha3.AArch64.frameDS 6 0 < 4096; decide)
    (by rw [hvia.depth]; exact hd') searchPre_local searchPost_local searchPostOut_local
    (Proof.Sha3.AArch64.sat_fnsA searchSat) searchLeak_local
  have hpub : ∀ s₁ s₂, (Proof.Dsa.parameterSearchAskedContract
        (abi.withFns (Impl.Dsa.AArch64.Fn.searchAddrs p.sha1.H p.sha256.H)) 864).pub s₁ s₂ →
      (Proof.Dsa.parameterSearchAskedContract abi 864).pub s₁ s₂ ∧
        ∀ g ∈ Impl.Dsa.AArch64.Fn.searchAddrs p.sha1.H p.sha256.H, s₁.syms g = s₂.syms g := fun _ _ h =>
    Proof.Sha3.AArch64.pub_fnsA (sig := Spec.Dsa.parameterSearchSig) (A := abi)
      (f := p.sha1.H.initN) (fs := [p.sha1.H.updN, p.sha1.H.finN, p.sha256.H.initN, p.sha256.H.updN, p.sha256.H.finN]) h
  have hok := parameterSearchOk 864
  rw [show 800 + Impl.Sha3.AArch64.frameDS (Impl.Dsa.AArch64.Fn.searchAddrs p.sha1.H p.sha256.H).length
    ([] : List (String × VReg)).length = 864 from by
      rw [show (Impl.Dsa.AArch64.Fn.searchAddrs p.sha1.H p.sha256.H).length = 6 from rfl]; decide] at he
  replace he : Verified target
      (Impl.Sha3.AArch64.entryS (Impl.Dsa.AArch64.Fn.searchAddrs p.sha1.H p.sha256.H) []
        ("vg_dsa_parameter_search_core" ++ v.suffix)
        (Impl.Frame.AArch64.framed
          (Impl.Dsa.AArch64.Generation.code p.sha1.H p.sha256.H (Impl.Dsa.AArch64.Fn.generator v.suffix v.mont.mm)
            (Impl.Dsa.AArch64.Fn.probablePrime v.suffix v.mont.mm v.roundMont.mm) true)))
      (Proof.Dsa.parameterSearchAskedContract
        (abi.withFns (Impl.Dsa.AArch64.Fn.searchAddrs p.sha1.H p.sha256.H)) 864) := by
    rw [show abi.withFns (Impl.Dsa.AArch64.Fn.searchAddrs p.sha1.H p.sha256.H) = abi.withFns [p.sha1.H.initN,
      p.sha1.H.updN, p.sha1.H.finN, p.sha256.H.initN, p.sha256.H.updN, p.sha256.H.finN] from rfl, asked_eqF]
    exact he
  exact Proof.Sha3.AArch64.recordedEntryS (d := 3) (.withFns .abi _) (.withFns .abi _)
    (Proof.Dsa.parameterSearchAsked_local _) (Impl.Scrub.AArch64.Clear.of_wf _) (Impl.Scrub.AArch64.Clear.of_keeps _)
    hvia he ⟨hok.room, hok.post, fun _ _ hp => hok.pub _ _ (hpub _ _ hp).1⟩ (by decide)
    (by show _ + Impl.Sha3.AArch64.frameDS 6 0 ≤ _; exact Nat.add_le_add_right hd' _) hs (.inr (.inl rfl))
    (fun s₁ s₂ hp => hp.2) (Nat.le_of_ble_eq_true rfl) (Proof.Sha3.AArch64.sat_fnsA (Generation.Refill.refill_satisfiable (.inr (.inr (.inr rfl)))))

theorem parameterSearch (p : Generation.Refill.Hashes) (v : RoundImpl) :
    VerifiedScrubbed target
      (Impl.Dsa.AArch64.Fn.parameterSearch p.sha1.H p.sha256.H v.suffix v.mont.mm v.roundMont.mm)
      (Spec.Dsa.parameterSearchContract (abi.withFns (Impl.Dsa.AArch64.Fn.searchAddrs p.sha1.H p.sha256.H)) (864 + 16 * 3 + 16)) 32 :=
  Proof.Dsa.parameterSearch_imp (parameterSearch_asked p v) id

theorem parameterSearch_public (p : Generation.Refill.Hashes) (v : RoundImpl) :
    Spec.Dsa.parameterSearchOut.Of (abi.withFns (Impl.Dsa.AArch64.Fn.searchAddrs p.sha1.H p.sha256.H))
      (Impl.Dsa.AArch64.Fn.parameterSearch p.sha1.H p.sha256.H v.suffix v.mont.mm v.roundMont.mm)
      (Spec.Dsa.parameterSearchContract (abi.withFns (Impl.Dsa.AArch64.Fn.searchAddrs p.sha1.H p.sha256.H)) (864 + 16 * 3 + 16)) :=
  Proof.Dsa.parameterSearch_public (parameterSearch_asked p v)

end VG.Proof.Dsa.AArch64.Scrub
