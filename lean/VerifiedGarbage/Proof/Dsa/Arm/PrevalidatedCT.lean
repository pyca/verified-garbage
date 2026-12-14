module

public import VerifiedGarbage.Proof.Dsa.Arm.Body
import VerifiedGarbage.Proof.Dsa.Arm.GenerateTrace
public import VerifiedGarbage.Proof.Dsa.Arm.GenerateCheck
import VerifiedGarbage.Proof.Dsa.Arm.VerifyCT
import VerifiedGarbage.Proof.Dsa.Arm.BodyTrace
import VerifiedGarbage.Proof.Dsa.Arm.ValidateTrace
public import VerifiedGarbage.Proof.Dsa.Arm.SignCorrect
import VerifiedGarbage.Proof.Dsa.Arm.ShapeTrace
import VerifiedGarbage.Proof.Dsa.Arm.Leaves
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Dsa.PackedBytes
import VerifiedGarbage.Proof.Dsa.OutputBytes
public import VerifiedGarbage.Impl.Dsa.Arm.Prevalidated
public import VerifiedGarbage.Spec.Dsa.Prevalidated
import VerifiedGarbage.Proof.Dsa.Arm.Shape
import VerifiedGarbage.Proof.Dsa.Validation

/-! ### `Dsa.Arm.Prevalidated`, which this module and modules that import it used -/

section

/-!
# DSA public-key validation and prevalidated verification on 32-bit ARM: correctness

The contracts the proofs are written against: `validateArm`, the domain
check's (`checkArm`) with a whole public key, whose result is
`Spec.Dsa.validatePublicKeyBytes`; and `prevArm`, verification's
(`verifyArm`) for a key whose exact bytes validate.

`validate_correct`: `vg_dsa_validate_public_key` returns whether the key
validates. `prevalidated_correct`: `vg_dsa_verify_prevalidated` returns
`Spec.Dsa.verifyBytes`, since rebuilding q − 2 in place of the checks of the
domain and public value leaves out only checks that the precondition makes
hold. Both restore the registers the ABI preserves.
-/

@[expose] public section

namespace VG.Proof.Dsa.Arm

open VG VG.Arm VG.Impl.Mont.Arm VG.Impl.Mont.Arm.Dynamic VG.Proof.Mont VG.Proof.Mont.Arm VG.Proof.Mont.Arm.Dyn
open VG.Impl.Dsa.Arm
open VG.Proof.Ecdsa.Arm (mask32 mask32_and)
open VG.Proof.X25519.Arm (Rest eval_eq wp_mov op2_imm)

variable {umaal : Bool}

/-! ## The contracts -/

/-- What `vg_dsa_validate_public_key` needs: `(key = r0, key_len = r1,
p_len = r2, q_len = r3, scratch = [sp], scratch_len = [sp + 4])`. -/
def validatePre (s : State) : Prop :=
  let key : Region := ⟨State.addr (s.gpr .r0), (s.gpr .r1).toNat⟩
  let scratch : Region := ⟨State.addr (arg s 0), (arg s 1).toNat * 8⟩
  let args : Region := ⟨State.addr s.sp, 8⟩
  s.sp.toNat + 8 ≤ 2 ^ 32 ∧ s.rd = [key, args] ∧ s.wr = [scratch] ∧
    key.Disjoint scratch ∧ scratch.Disjoint args ∧
    (s.gpr .r0).toNat + (s.gpr .r1).toNat ≤ 2 ^ 32 ∧ (arg s 0).toNat + (arg s 1).toNat * 8 ≤ 2 ^ 32 ∧
    Spec.Dsa.lengthsValid (s.gpr .r2).toNat (s.gpr .r3).toNat ∧
    (s.gpr .r1).toNat = 3 * (s.gpr .r2).toNat + (s.gpr .r3).toNat ∧
    Spec.Dsa.scratchWords (s.gpr .r2).toNat ≤ (arg s 1).toNat

/-- The bytes of the key. -/
abbrev validateKey (s : State) : List Byte := Spec.Rsa.bytesAt s.mem (State.addr (s.gpr .r0)) (s.gpr .r1).toNat

/-- The result of the validation in a state. -/
abbrev validateRes (s : State) : Bool :=
  Spec.Dsa.validatePublicKeyBytes (s.gpr .r2).toNat (s.gpr .r3).toNat (validateKey s)

/-- What validation may leak: the key. -/
abbrev validateLeak (s : State) : List Nat :=
  Spec.Dsa.publicBytesLeak (s.gpr .r2).toNat (s.gpr .r3).toNat (validateKey s)

def validateArm : Contract isa where
  pre := validatePre
  post s s' := (BitVec.setWidth 32 (s'.gpr .r1 ++ s'.gpr .r0)).toNat = if validateRes s then 1 else 0
  pub s₁ s₂ := s₁.sp = s₂.sp ∧ validateLeak s₁ = validateLeak s₂ ∧
    s₁.gpr .r0 = s₂.gpr .r0 ∧ s₁.gpr .r1 = s₂.gpr .r1 ∧ s₁.gpr .r2 = s₂.gpr .r2 ∧
    s₁.gpr .r3 = s₂.gpr .r3 ∧ ∀ i < 2, arg s₁ i = arg s₂ i

/-- What `vg_dsa_verify_prevalidated` needs: `verifyPre`, and a key whose
exact bytes validate. -/
def prevPre (s : State) : Prop :=
  verifyPre s ∧ Spec.Dsa.validatePublicKeyBytes (s.gpr .r2).toNat (s.gpr .r3).toNat
    (Spec.Rsa.bytesAt s.mem (State.addr (s.gpr .r0)) (s.gpr .r1).toNat) = true

def prevArm : Contract isa where
  pre := prevPre
  post := verifyArm.post
  pub := verifyArm.pub

/-! ## Validation -/

/-- The key's components, at a state with the environment of validation. -/
theorem validateIn {s t : State} {base : Addr} {size : Nat} (h : validatePre s) (hb : State.addr (arg s 0) = base)
    (hsz : (arg s 1).toNat * 8 = size) (E : Env s base size (checkFields s) t) :
    Input t base size (.input .p) (s.gpr .r2).toNat
        (Spec.Dsa.decodeBE (Spec.Rsa.bytesAt s.mem (State.addr (s.gpr .r0)) (s.gpr .r2).toNat)) ∧
      Input t base size (.input .q) (s.gpr .r3).toNat
        (Spec.Dsa.decodeBE (Spec.Rsa.bytesAt s.mem (State.addr (s.gpr .r0) + BitVec.ofNat 64 (s.gpr .r2).toNat)
          (s.gpr .r3).toNat)) ∧
      Input t base size (.input .g) (s.gpr .r2).toNat
        (Spec.Dsa.decodeBE (Spec.Rsa.bytesAt s.mem
          (State.addr (s.gpr .r0) + BitVec.ofNat 64 ((s.gpr .r2).toNat + (s.gpr .r3).toNat)) (s.gpr .r2).toNat)) ∧
      Input t base size (.input .y) (s.gpr .r2).toNat
        (Spec.Dsa.decodeBE (Spec.Rsa.bytesAt s.mem
          (State.addr (s.gpr .r0) + BitVec.ofNat 64 (2 * (s.gpr .r2).toNat + (s.gpr .r3).toNat))
          (s.gpr .r2).toNat)) := by
  subst hb hsz
  obtain ⟨_, hrd, _, dKS, _, fK, _, hv, hr1, hsw⟩ := h
  have v := hv
  unfold Spec.Dsa.lengthsValid at v
  have hz : 12016 ≤ (arg s 1).toNat * 8 := by unfold Spec.Dsa.scratchWords at hsw; omega_arith
  have kr : (⟨State.addr (s.gpr .r0), (s.gpr .r1).toNat⟩ : Region) ∈ s.rd ++ s.wr := by rw [hrd]; simp
  have ip := input_of E (p := .input .p) (by decide : Impl.Dsa.Layout.Field.p ≠ .mask) (o := 0)
    (len := (s.gpr .r2).toNat)
    (by rw [BitVec.add_zero]; exact E.field (d := 64) (v := s.gpr .r0) (by simp)) kr fK (by omega_arith) (.inr rfl) dKS hz
  rw [BitVec.add_zero] at ip
  have cg := fun {a : Nat} {xs : List (BitVec 32)} (h : (xs.map BitVec.toNat).sum = a) =>
    (sum_ofNat (s.gpr .r0) xs).trans (congrArg (fun n => s.gpr .r0 + BitVec.ofNat 32 n) h)
  refine ⟨ip, input_of E (p := .input .q) (by decide : Impl.Dsa.Layout.Field.q ≠ .mask) ?_ kr fK (by omega_arith)
      (.inl (by omega_arith)) dKS hz,
    input_of E (p := .input .g) (by decide : Impl.Dsa.Layout.Field.g ≠ .mask) ?_ kr fK (by omega_arith)
      (.inl (by omega_arith)) dKS hz,
    input_of E (p := .input .y) (by decide : Impl.Dsa.Layout.Field.y ≠ .mask) ?_ kr fK (by omega_arith)
      (.inl (by omega_arith)) dKS hz⟩
  · exact (E.field (d := 68) (v := s.gpr .r0 + s.gpr .r2) (by simp)).trans
      (cg (xs := [s.gpr .r2]) (by simp))
  · exact (E.field (d := 72) (v := s.gpr .r0 + s.gpr .r2 + s.gpr .r3) (by simp)).trans
      (cg (xs := [s.gpr .r2, s.gpr .r3]) (by simp))
  · exact (E.field (d := 76) (v := s.gpr .r0 + s.gpr .r2 + s.gpr .r3 + s.gpr .r2) (by simp)).trans
      (cg (xs := [s.gpr .r2, s.gpr .r3, s.gpr .r2]) (by simp; omega_arith))

/-- Validation, by the checks the code makes. -/
theorem validateRes_eq {s : State} (h : validatePre s) :
    validateRes s = decide (shapeValid
        (Spec.Dsa.decodeBE (Spec.Rsa.bytesAt s.mem (State.addr (s.gpr .r0)) (s.gpr .r2).toNat))
        (Spec.Dsa.decodeBE (Spec.Rsa.bytesAt s.mem (State.addr (s.gpr .r0) + BitVec.ofNat 64 (s.gpr .r2).toNat)
          (s.gpr .r3).toNat)) ∧
      publicChecks
        (Spec.Dsa.decodeBE (Spec.Rsa.bytesAt s.mem (State.addr (s.gpr .r0)) (s.gpr .r2).toNat))
        (Spec.Dsa.decodeBE (Spec.Rsa.bytesAt s.mem (State.addr (s.gpr .r0) + BitVec.ofNat 64 (s.gpr .r2).toNat)
          (s.gpr .r3).toNat))
        (Spec.Dsa.decodeBE (Spec.Rsa.bytesAt s.mem
          (State.addr (s.gpr .r0) + BitVec.ofNat 64 ((s.gpr .r2).toNat + (s.gpr .r3).toNat)) (s.gpr .r2).toNat))
        (Spec.Dsa.decodeBE (Spec.Rsa.bytesAt s.mem
          (State.addr (s.gpr .r0) + BitVec.ofNat 64 (2 * (s.gpr .r2).toNat + (s.gpr .r3).toNat))
          (s.gpr .r2).toNat))) :=
  VG.Proof.Dsa.validatePublicKeyBytes_eq h.2.2.2.2.2.2.2.1
    (by simp only [validateKey, Spec.Rsa.bytesAt, List.length_map, List.length_range]; exact h.2.2.2.2.2.2.2.2.1)
    (verifyKey _ _ (by have := h.2.2.2.2.2.2.2.2.1; omega_arith))

theorem validate_correct {s : State} (h : validatePre s) :
    WP isa (Prevalidated.validate umaal) s fun t => abiPreserved s t ∧ validateArm.post s t := by
  obtain ⟨hsp, hrd, hwr, _, _, _, hsb, hv, _, hsw⟩ := id h
  have v := hv
  unfold Spec.Dsa.lengthsValid at v
  have hs16 : 128 * (s.gpr .r2).toNat ≤ (arg s 1).toNat * 8 := by unfold Spec.Dsa.scratchWords at hsw; omega_arith
  obtain ⟨wp, wq, qp, q32, q0, p128⟩ := width_of hv
  have spec := validateRes_eq h
  simp only [Prevalidated.validate, Core.sequence, List.foldr]
  refine WP.seq (WP.mono (checkEntry_of hsp (by rw [hrd]; simp) hwr hsb hv hsw) fun u I => ?_)
  have E₀ := Env.of_installed I (by omega_arith)
  have fok := checkFields_ok s
  refine WP.seq (genDispatch_ok (Prevalidated.validateSized umaal) _ E₀.ws (by omega_arith) (genWidths_mem hv) (by decide)
    (by rw [E₀.field (d := 100) (v := s.gpr .r2) (by simp)]) (by rw [E₀.field (d := 104) (v := s.gpr .r3) (by simp)])
    fun t₁ R₁ M₁ => ?_)
  have E₁ := E₀.of_mem R₁ (by decide) M₁
  have hz : 12016 ≤ (arg s 1).toNat * 8 := by omega_arith
  obtain ⟨Ip₁, Iq₁, -, -⟩ := validateIn h rfl rfl E₁
  unfold Prevalidated.validateSized
  refine WP.seq (WP.mono (check_ok E₁.ws hz wp wq Ip₁.toReady Iq₁.toReady Ip₁.value Iq₁.value)
    fun t₂ ⟨Z, M, _, R₂, O₂⟩ => ?_)
  have E₂ := E₁.keep fok R₂ (by decide) O₂ (fun r hr => by
    simp only [shapeRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simp only <;> omega_arith)
  refine WP.ite t₂.z (eval_eq _) (fun ht => ?_) (fun hf => ?_)
  · -- A rejected shape.
    have nv := of_decide_eq_true (Z ▸ ht)
    refine wp_mov (op2_imm (by decide)) fun t₃ v₃ => WP.block_nil ?_
    refine finish_ok (E₂.ws.of_upd v₃ (by decide)) (by omega_arith) (fun i hi => by rw [v₃.mem]; exact E₂.saved i hi)
      (v₃.sp.trans E₂.sp) fun u A r0 _ => ⟨A, ?_⟩
    have : validateRes s = false := by
      rw [spec]
      exact decide_eq_false fun hc => nv hc.1
    show (BitVec.setWidth 32 (u.gpr .r1 ++ u.gpr .r0)).toNat = if validateRes s = true then 1 else 0
    rw [this, BitVec.setWidth_append_eq_right, r0, v₃.gpr]
    rfl
  · have valid : shapeValid _ _ := Classical.not_not.mp (of_decide_eq_false (Z ▸ hf))
    obtain ⟨Ip, Iq, Ig, Iy⟩ := validateIn h rfl rfl E₂
    obtain ⟨hP, hPo, hQ, hQo⟩ := shape_bounds valid
    have hm : maskW (State.addr (arg s 0)) t₂ = BitVec.allOnes 32 := by
      rw [M]; unfold mask32; split
      · rfl
      · contradiction
    refine WP.seq (WP.mono (PublicValidation.call_ok ⟨E₂.ws, by omega_arith, wp, wq, qp, q32⟩ Ip Iq Ig Iy hP hPo hQ hQo)
      fun t₃ ⟨F₃, _, Rn₃⟩ => ?_)
    have E₃ := E₂.keep fok Rn₃.rest (by decide) Rn₃.mem (fun r hr => by
      simp only [runRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> simp only <;> omega_arith)
    rw [hm, BitVec.allOnes_and] at F₃
    refine WP.mono (result_ok E₃.ws (by omega_arith) _ F₃) fun t₄ ⟨r0₄, R₄, M₄⟩ => ?_
    refine finish_ok (E₃.ws.of_rest R₄ (by decide)) (by omega_arith) (fun i hi => by rw [M₄]; exact E₃.saved i hi)
      (R₄.sp.trans E₃.sp) fun u A r0 _ => ⟨A, ?_⟩
    show (BitVec.setWidth 32 (u.gpr .r1 ++ u.gpr .r0)).toNat = if validateRes s = true then 1 else 0
    rw [status_toNat (r0.trans r0₄), spec]
    simp only [decide_eq_true_eq, valid, true_and]

/-! ## Prevalidated verification -/

/-! ### The scalars

`Prevalidated.scalars`: q − 2, the signature's ranges and the scalars u₁ and u₂, inline
(`scalarsInline_ok`) or by a call of `vg_dsa_verify_scalars_{q_len}` (`scalarsCall_ok`), which
saves the registers it uses where the public-key validator does (`PublicValidation.save`). -/

/-- What the scalars leave: the flag `&=` the signature's ranges, and `u₁` and `u₂` at `u` and `v`. -/
structure ScalarsOut (base : Addr) (qLen Q R S D : Nat) (s t : State) : Prop where
  mask : maskW base t = maskW base s &&& mask32 ((0 < R ∧ R < Q) ∧ (0 < S ∧ S < Q))
  u : localVal base t Impl.Dsa.Layout.u qLen = D % Q * (S ^ (Q - 2) % Q) % Q
  v : localVal base t Impl.Dsa.Layout.v qLen = R * (S ^ (Q - 2) % Q) % Q

theorem scalarsInline_ok {s : State} {base : Addr} {size pLen qLen nP nQ Q R S D c : Nat}
    (Sc : Sched s base size pLen qLen nP nQ) (Iq : Input s base size (.input .q) qLen Q)
    (Ir : Input s base size (.input .signature) qLen R) (Is : Input s base size .signatureS qLen S)
    (Id : Input s base size (.input .digest) c D) (hc : countValue base s Core.digestPrefix = c)
    (hQ : 255 < Q) (hQo : Q % 2 = 1) :
    WP isa (Prevalidated.scalarsInline umaal qLen) s fun t =>
      ScalarsOut base qLen Q R S D s t ∧ ValidationRun base s t := by
  obtain ⟨q4, qp, p384, q32, pw, qw⟩ := Sc.lens
  have big := Sc.big
  have fits := Sc.fits
  have Qlt := operand_lt_of Iq
  have L2 : Impl.Dsa.Layout.qMinusTwo = 14912 := rfl
  obtain ho : 12016 ≤ Impl.Dsa.Layout.qMinusTwo ∧ Impl.Dsa.Layout.qMinusTwo + qLen ≤ 15712 := by omega_using [q32, L2]
  unfold Prevalidated.scalarsInline Core.sequence
  dsimp only [List.foldr]
  -- q − 2
  refine WP.seq (WP.mono (minus_ok (output := Impl.Dsa.Layout.qMinusTwo) Sc.ws (by omega_using [big]) Sc.wq Iq.toReady
    Iq.value (by omega_using [hQ]) hQo (by omega_using [hQ]) (by decide) (by decide) (by omega_using [q32, big, L2]) (by decide))
    fun u₁ ⟨B₁, St₁⟩ => ?_)
  obtain L₁ : localVal base u₁ Impl.Dsa.Layout.qMinusTwo qLen = Q - 2 := localVal_of_bytes B₁ (by omega_using [Qlt])
  obtain Sc₁ := Sc.stage St₁
  obtain r₁ : ∀ {p : Impl.Dsa.Layout.Pointer} {len v : Nat}, Input s base size p len v → Input u₁ base size p len v :=
    fun I => I.next Sc St₁ (.inr ho)
  -- the signature's ranges
  refine WP.seq (WP.seq (WP.mono (range_ok Sc₁.ws (by omega_arith) Sc.wq (r₁ Iq).toReady (r₁ Ir).toReady false)
    fun u₂ ⟨F₂, St₂⟩ => WP.mono (range_ok (St₂.ws Sc₁.ws) (by omega_arith) Sc.wq
      ((r₁ Iq).next Sc₁ St₂ (.inl ⟨rfl, rfl⟩)).toReady ((r₁ Is).next Sc₁ St₂ (.inl ⟨rfl, rfl⟩)).toReady false)
    fun u₃ ⟨F₃, St₃⟩ => ?_))
  rw [(r₁ Iq).value, (r₁ Ir).value] at F₂
  rw [((r₁ Iq).next Sc₁ St₂ (.inl ⟨rfl, rfl⟩)).value, ((r₁ Is).next Sc₁ St₂ (.inl ⟨rfl, rfl⟩)).value] at F₃
  obtain Sc₃ := (Sc₁.stage St₂).stage St₃
  obtain r₃ : ∀ {p : Impl.Dsa.Layout.Pointer} {len v : Nat}, Input s base size p len v → Input u₃ base size p len v :=
    fun I => ((r₁ I).next Sc₁ St₂ (.inl ⟨rfl, rfl⟩)).next (Sc₁.stage St₂) St₃ (.inl ⟨rfl, rfl⟩)
  obtain L₃ : localVal base u₃ Impl.Dsa.Layout.qMinusTwo qLen = Q - 2 := by
    rw [St₃.localVal_eq (by decide) (by omega_arith) (by omega_arith) (by omega_arith),
      St₂.localVal_eq (by decide) (by omega_arith) (by omega_arith) (by omega_arith), L₁]
  obtain C₃ : countValue base u₃ Core.digestPrefix = c := by
    rw [countValue_stage St₃ (by omega_arith), countValue_stage St₂ (by omega_arith),
      countValue_stage St₁ (by omega_using [L2]), hc]
  -- u₁ and u₂
  refine WP.seq (WP.mono (verifyScalars_ok Sc₃ (r₃ Iq) (r₃ Ir) (r₃ Is) (r₃ Id) C₃ L₃ hQ hQo)
    fun u₄ ⟨U₄, V₄, M₄, Rn₄⟩ => WP.block_nil ⟨⟨?_, U₄, V₄⟩, ?_⟩)
  · rw [M₄, F₃, F₂, St₁.maskW (by omega_using [L2]), BitVec.and_assoc, mask32_and]
    exact congrArg _ (mask32_iff (by simp only [Bool.false_eq_true, ↓reduceIte]))
  · exact (((St₁.validationRun (.inr ho)).trans (St₂.validationRun (.inl ⟨rfl, rfl⟩))).trans
      (St₃.validationRun (.inl ⟨rfl, rfl⟩))).trans Rn₄

/-- The value of an operand that is not a computed value depends on the memory alone. -/
theorem pointerValue_mem {s t : State} {base : Addr} {p : Impl.Dsa.Layout.Pointer} (hp : ∀ o, p ≠ .local o) (M : t.mem = s.mem) :
    pointerValue base t p = pointerValue base s p := by
  cases p with
  | input f => simp only [pointerValue, M]
  | «local» o => exact absurd rfl (hp o)
  | signatureS => simp only [pointerValue, M]

theorem input_mem' {s t : State} {base : Addr} {size len v : Nat} {p : Impl.Dsa.Layout.Pointer} (hp : ∀ o, p ≠ .local o)
    (I : Input s base size p len v) (M : t.mem = s.mem) (R : t.rd = s.rd) (W : t.wr = s.wr) :
    Input t base size p len v := by
  have P := pointerValue_mem (base := base) hp M
  exact ⟨⟨I.ok, by rw [P]; exact I.fits, by rw [P, R, W]; exact I.reads,
    by rw [P]; exact I.apart⟩, by rw [P]; exact I.outside, by rw [operand, P, M]; exact I.value⟩

theorem countValue_mem {s t : State} {base : Addr} {c : Core.Count} (M : t.mem = s.mem) :
    countValue base t c = countValue base s c := by
  cases c <;> simp only [countValue, M]

/-- `vg_dsa_verify_scalars_{q_len}`, from its entry: the registers the ABI preserves kept, and only
the working space's scratch changed. -/
theorem scalarsBody_ok {s : State} {base : Addr} {size pLen qLen nP nQ Q R S D c : Nat}
    (E : Pow.Entry s base size) (big : 15712 < size)
    (wp : Width pLen nP) (wq : Width qLen nQ) (qp : qLen ≤ pLen) (q32 : qLen ≤ 32)
    (Iq : Input s base size (.input .q) qLen Q)
    (Ir : Input s base size (.input .signature) qLen R) (Is : Input s base size .signatureS qLen S)
    (Id : Input s base size (.input .digest) c D) (hc : countValue base s Core.digestPrefix = c)
    (hQ : 255 < Q) (hQo : Q % 2 = 1) :
    WP isa (Prevalidated.scalarsBody umaal qLen) s fun t =>
      ScalarsOut base qLen Q R S D s t ∧ Outs base PublicValidation.scratch s.mem t.mem ∧
      (∀ r ∈ preserved, t.gpr r = s.gpr r) ∧ t.sp = s.sp ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  unfold Prevalidated.scalarsBody PublicValidation.save
  refine WP.seq (wp_mov (VG.Proof.X25519.Arm.op2_reg s .r0) fun s₁ U => ?_)
  have W₁ : Ws s₁ base size := ⟨by rw [U.gpr]; exact E.wb, U.wr ▸ E.wr, E.nowrap⟩
  refine WP.mono (Pow.stores_ok PublicValidation.slots W₁ (PublicValidation.slots_fit (by omega_using [big]))
    (by unfold Pow.Apart; decide)) fun s₂ ⟨Saved, O, R⟩ => ?_
  have S₂ : Sched s₂ base size pLen qLen nP nQ := ⟨W₁.of_rest R (by decide), big, wp, wq, qp, q32⟩
  have hO : ∀ r ∈ Pow.words PublicValidation.slots, r.1 + r.2 ≤ 64 ∨ 116 ≤ r.1 := by decide
  obtain C₂ : countValue base s₂ Core.digestPrefix = c := by
    rw [countValue_keep O hO (by simp only [CountOk, Core.digestPrefix]; decide), countValue_mem U.mem, hc]
  refine WP.seq (WP.mono (scalarsInline_ok S₂
    (PublicValidation.input_stores (input_mem' (fun _ h => nomatch h) Iq U.mem U.rd U.wr) R O)
    (PublicValidation.input_stores (input_mem' (fun _ h => nomatch h) Ir U.mem U.rd U.wr) R O)
    (PublicValidation.input_stores (input_mem' (fun _ h => nomatch h) Is U.mem U.rd U.wr) R O)
    (PublicValidation.input_stores (input_mem' (fun _ h => nomatch h) Id U.mem U.rd U.wr) R O) C₂ hQ hQo)
    fun s₃ ⟨SO, Run⟩ => ?_)
  refine WP.mono (Pow.loads_ok PublicValidation.slots (Run.ws S₂.ws) (PublicValidation.slots_fit (by omega_using [big]))
    (by decide) (by decide)) fun t ⟨L, R₄, M⟩ => ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have K := maskW_keep O (by
      intro r hr
      have H := PublicValidation.slots_words r hr
      exact .inr (by omega_using [H]))
    rw [show maskW base t = maskW base s₃ from congrArg (fun m => m.readW (off base 116) 32) M, SO.mask, K,
      show maskW base s₁ = maskW base s from congrArg (fun m => m.readW (off base 116) 32) U.mem]
  · rw [localVal, M]; exact SO.u
  · rw [localVal, M]; exact SO.v
  · rw [M, ← U.mem]
    exact (Pow.outs_within O PublicValidation.words_scratch).trans (Pow.outs_within Run.mem PublicValidation.run_scratch)
  · intro r hr
    have hr' : r ∈ PublicValidation.slots.map (·.1) := hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr'
    have H := PublicValidation.slots_words _ (List.mem_map_of_mem (f := fun x => (x.2, 4)) hx)
    rw [L x hx, Run.saved x.2 (by omega) (by omega), Saved x hx, U.other _ (by
        simp only [PublicValidation.slots, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
  · rw [R₄.sp, Run.rest.sp, R.sp, U.sp]
  · rw [R₄.rd, Run.rest.rd, R.rd, U.rd]
  · rw [R₄.wr, Run.rest.wr, R.wr, U.wr]

/-- The call's first instructions: the working space in `r11`, which the function keeps, and `r0`. -/
theorem scalarsHead_ok {s : State} :
    WP isa (.block [.mov .r11 (.reg .r12), .mov .r0 (.reg .r12)]) s fun u =>
      u.gpr .r11 = s.gpr .r12 ∧ u.gpr .r0 = s.gpr .r12 ∧ Rest [.r0, .r11] s u ∧ u.mem = s.mem :=
  wp_mov (VG.Proof.X25519.Arm.op2_reg s .r12) fun s₁ U₁ => wp_mov (VG.Proof.X25519.Arm.op2_reg s₁ .r12) fun u U₂ =>
    WP.block_nil ⟨by rw [U₂.other _ (by decide), U₁.gpr], by rw [U₂.gpr, U₁.other _ (by decide)],
      (U₁.rest (by decide)).trans (U₂.rest (by decide)), by rw [U₂.mem, U₁.mem]⟩

theorem scalarsCall_ok {s : State} {base : Addr} {size pLen qLen nP nQ Q R S D c : Nat}
    (Sc : Sched s base size pLen qLen nP nQ) (Iq : Input s base size (.input .q) qLen Q)
    (Ir : Input s base size (.input .signature) qLen R) (Is : Input s base size .signatureS qLen S)
    (Id : Input s base size (.input .digest) c D) (hc : countValue base s Core.digestPrefix = c)
    (hQ : 255 < Q) (hQo : Q % 2 = 1) :
    WP isa (Prevalidated.scalarsCall umaal qLen) s fun t => ScalarsOut base qLen Q R S D s t ∧ Run base s t := by
  unfold Prevalidated.scalarsCall
  refine WP.seq (WP.mono scalarsHead_ok fun u ⟨h11, h0, R, M⟩ => ?_)
  have E : Pow.Entry u.callEntry base size :=
    ⟨by rw [State.callEntry_gpr _ (by decide), h0, Sc.ws.wb], by rw [State.callEntry_wr, R.wr]; exact Sc.ws.wr,
      Sc.ws.nowrap⟩
  have Mu : u.callEntry.mem = s.mem := M
  have Ru : u.callEntry.rd = s.rd := R.rd
  have Wu : u.callEntry.wr = s.wr := R.wr
  obtain ⟨tr, v, Ex, SO, O, Regs, SP, RD, WR⟩ := scalarsBody_ok (umaal := umaal) E Sc.big Sc.wp Sc.wq Sc.qp Sc.q32
    (input_mem' (fun _ h => nomatch h) Iq Mu Ru Wu) (input_mem' (fun _ h => nomatch h) Ir Mu Ru Wu)
    (input_mem' (fun _ h => nomatch h) Is Mu Ru Wu) (input_mem' (fun _ h => nomatch h) Id Mu Ru Wu)
    ((countValue_mem Mu).trans hc) hQ hQo
  have Ret : isa.ret u.callEntry v = some v := by
    have L := Regs .lr (by decide)
    simp only [isa, ret, L, ite_true]
  have v11 : v.gpr .r11 = s.gpr .r12 := by rw [Regs _ (by decide), State.callEntry_gpr _ (by decide), h11]
  refine WP.seq ⟨_, v, .call (call_callEntry u) Ex Ret,
    wp_mov (VG.Proof.X25519.Arm.op2_reg v .r11) fun t U => WP.block_nil ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
  · rw [show maskW base t = maskW base v from congrArg (fun m => m.readW (off base 116) 32) U.mem, SO.mask]
    rw [show maskW base u.callEntry = maskW base s from congrArg (fun m => m.readW (off base 116) 32) Mu]
  · rw [localVal, U.mem]; exact SO.u
  · rw [localVal, U.mem]; exact SO.v
  · refine ⟨⟨fun r hr => ?_, by rw [U.rd, RD, Ru], by rw [U.wr, WR, Wu], by rw [U.sp, SP, State.callEntry_sp, R.sp]⟩, ?_⟩
    · have hr12 : r = .r12 := by revert hr; cases r <;> decide
      subst r
      rw [U.gpr, v11]
    · rw [U.mem, ← Mu]
      exact O

theorem scalars_ok {s : State} {base : Addr} {size pLen qLen nP nQ Q R S D c : Nat}
    (Sc : Sched s base size pLen qLen nP nQ) (Iq : Input s base size (.input .q) qLen Q)
    (Ir : Input s base size (.input .signature) qLen R) (Is : Input s base size .signatureS qLen S)
    (Id : Input s base size (.input .digest) c D) (hc : countValue base s Core.digestPrefix = c)
    (hQ : 255 < Q) (hQo : Q % 2 = 1) :
    WP isa (Prevalidated.scalars umaal qLen) s fun t => ScalarsOut base qLen Q R S D s t ∧ Run base s t := by
  unfold Prevalidated.scalars
  split
  · exact scalarsCall_ok Sc Iq Ir Is Id hc hQ hQo
  · exact WP.mono (scalarsInline_ok Sc Iq Ir Is Id hc hQ hQo) fun _ ⟨O, Rn⟩ => ⟨O, Rn.toRun⟩

/-- The prevalidated verifier's body: q − 2, the checks of the signature,
and the result, for a key whose public checks hold. -/
theorem prevBody_ok {s : State} {base : Addr} {size pLen qLen nP nQ P Q G Y R S D c : Nat}
    (Sc : Sched s base size pLen qLen nP nQ)
    (Ip : Input s base size (.input .p) pLen P) (Iq : Input s base size (.input .q) qLen Q)
    (Ig : Input s base size (.input .g) pLen G) (Iy : Input s base size (.input .y) pLen Y)
    (Ir : Input s base size (.input .signature) qLen R) (Is : Input s base size .signatureS qLen S)
    (Id : Input s base size (.input .digest) c D) (hc : countValue base s Core.digestPrefix = c)
    (hP : 1 < P) (hPo : P % 2 = 1) (hQ : 255 < Q) (hQo : Q % 2 = 1)
    (hm : maskW base s = BitVec.allOnes 32) (pub : publicChecks P Q G Y) :
    WP isa (Prevalidated.body umaal pLen qLen) s fun t =>
      t.gpr .r0 = (if verifyChecks P Q G Y R S D then 1 else 0) ∧ Run base s t := by
  obtain ⟨q4, qp, p384, q32, pw, qw⟩ := Sc.lens
  have big := Sc.big
  have fits := Sc.fits
  have Lu : Impl.Dsa.Layout.u = 14816 := rfl
  unfold Prevalidated.body Prevalidated.compute Core.sequence
  dsimp only [List.foldr]
  refine WP.seq (WP.seq (WP.mono (scalars_ok Sc Iq Ir Is Id hc hQ hQo) fun u₁ ⟨O₁, Rn₁⟩ => ?_))
  obtain Sc₁ := Sc.run Rn₁
  obtain r₁ : ∀ {p : Impl.Dsa.Layout.Pointer} {len v : Nat}, Input s base size p len v → Input u₁ base size p len v :=
    fun I => I.run Rn₁ (by omega_arith) fits
  refine WP.seq (WP.mono (verifyPowers_ok Sc₁ (r₁ Ip) (r₁ Iq) (r₁ Ig) (r₁ Iy) O₁.u O₁.v hP hPo hQ hQo)
    fun u₂ ⟨V₂, M₂, Rn₂⟩ => ?_)
  obtain Sc₂ := Sc₁.run Rn₂
  obtain Ir₂ := (r₁ Ir).run Rn₂ (by omega_arith) fits
  refine WP.seq (WP.mono (equalValues_ok Sc₂.ws (by omega_arith) Sc.wq
    (localReady (o := Impl.Dsa.Layout.u) Sc₂.ws (by omega_arith) (by omega_arith) (by omega_arith)) Ir₂.toReady)
    fun u₃ ⟨F₃, St₃⟩ => WP.block_nil ?_)
  rw [local_operand Sc₂.ws (by omega_arith), V₂, Ir₂.value] at F₃
  have hm' : maskW base u₃ = mask32 (verifyChecks P Q G Y R S D) := by
    rw [F₃, M₂, O₁.mask, hm, BitVec.allOnes_and, mask32_and]
    exact mask32_iff ⟨fun h => ⟨pub, h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.2.1, h.2.2.1⟩, h.2.2.2⟩⟩
  exact WP.mono (result_ok (St₃.ws Sc₂.ws) (by omega_using [big]) _ hm') fun t ⟨r0, Rt, Mt⟩ =>
    ⟨r0, ((Rn₁.trans Rn₂).trans (St₃.run (.inl ⟨rfl, rfl⟩))).trans ⟨Rt.mono (by decide), fun x _ => by rw [Mt]⟩⟩

/-- The checks that the key's validation makes hold. -/
theorem prevPre_checks {s : State} (h : prevPre s) :
    shapeValid (Spec.Dsa.decodeBE (Spec.Rsa.bytesAt s.mem (State.addr (s.gpr .r0)) (s.gpr .r2).toNat))
        (Spec.Dsa.decodeBE (Spec.Rsa.bytesAt s.mem (State.addr (s.gpr .r0) + BitVec.ofNat 64 (s.gpr .r2).toNat)
          (s.gpr .r3).toNat)) ∧
      publicChecks
        (Spec.Dsa.decodeBE (Spec.Rsa.bytesAt s.mem (State.addr (s.gpr .r0)) (s.gpr .r2).toNat))
        (Spec.Dsa.decodeBE (Spec.Rsa.bytesAt s.mem (State.addr (s.gpr .r0) + BitVec.ofNat 64 (s.gpr .r2).toNat)
          (s.gpr .r3).toNat))
        (Spec.Dsa.decodeBE (Spec.Rsa.bytesAt s.mem
          (State.addr (s.gpr .r0) + BitVec.ofNat 64 ((s.gpr .r2).toNat + (s.gpr .r3).toNat)) (s.gpr .r2).toNat))
        (Spec.Dsa.decodeBE (Spec.Rsa.bytesAt s.mem
          (State.addr (s.gpr .r0) + BitVec.ofNat 64 (2 * (s.gpr .r2).toNat + (s.gpr .r3).toNat))
          (s.gpr .r2).toNat)) := by
  have hr1 := h.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have keyLen : (Spec.Rsa.bytesAt s.mem (State.addr (s.gpr .r0)) (s.gpr .r1).toNat).length =
      3 * (s.gpr .r2).toNat + (s.gpr .r3).toNat := by
    simp only [Spec.Rsa.bytesAt, List.length_map, List.length_range]; exact hr1
  exact of_decide_eq_true ((VG.Proof.Dsa.validatePublicKeyBytes_eq h.1.2.2.2.2.2.2.2.2.2.2.2.1 keyLen
    (verifyKey _ _ (by omega_arith))).symm.trans h.2)

theorem prevalidated_correct {s : State} (h : prevPre s) :
    WP isa (Prevalidated.verify umaal) s fun t => abiPreserved s t ∧ verifyArm.post s t := by
  have checks := prevPre_checks h
  obtain ⟨h, -⟩ := h
  obtain ⟨hsp, hrd, hwr, dKS, dSS, dDS, _, fK, fS, fD, fW, hv, hr1, hs1, hsw⟩ := id h
  have v := hv
  unfold Spec.Dsa.lengthsValid at v
  have hs16 : 128 * (s.gpr .r2).toNat ≤ (arg s 5).toNat * 8 := by unfold Spec.Dsa.scratchWords at hsw; omega_arith
  obtain ⟨wp, wq, qp, q32, q0, p128⟩ := width_of hv
  have keyLen : (Spec.Rsa.bytesAt s.mem (State.addr (s.gpr .r0)) (s.gpr .r1).toNat).length =
      3 * (s.gpr .r2).toNat + (s.gpr .r3).toNat := by
    simp only [Spec.Rsa.bytesAt, List.length_map, List.length_range]; exact hr1
  simp only [Prevalidated.verify, Core.sequence, List.foldr]
  refine WP.seq (WP.mono (verifyEntry_ok h) fun u I => ?_)
  have E₀ := Env.of_installed I (by omega_arith)
  have fok := verifyFields_ok s
  refine WP.seq (genDispatch_ok (Prevalidated.sized umaal) _ E₀.ws (by omega_arith) (genWidths_mem hv) (by decide)
    (by rw [E₀.field (d := 100) (v := s.gpr .r2) (by simp)]) (by rw [E₀.field (d := 104) (v := s.gpr .r3) (by simp)])
    fun t₁ R₁ M₁ => ?_)
  have E₁ := E₀.of_mem R₁ (by decide) M₁
  have hz : 12016 ≤ (arg s 5).toNat * 8 := by omega_arith
  obtain ⟨Ip₁, Iq₁, -, -⟩ := verifyKeyIn h rfl rfl E₁
  unfold Prevalidated.sized
  refine WP.seq (WP.mono (check_ok E₁.ws hz wp wq Ip₁.toReady Iq₁.toReady Ip₁.value Iq₁.value)
    fun t₂ ⟨Z, M, D₂, R₂, O₂⟩ => ?_)
  have E₂ := E₁.keep fok R₂ (by decide) O₂ (fun r hr => by
    simp only [shapeRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simp only <;> omega_arith)
  refine WP.ite t₂.z (eval_eq _) (fun ht => ?_) (fun hf => ?_)
  · -- Unreachable for a validated key, but the code rejects the shape as the verifier does.
    have nv := of_decide_eq_true (Z ▸ ht)
    have rej : verifyRes s = false :=
      VG.Proof.Dsa.verifyBytes_invalid_shape (by rw [verifyKey _ _ (by omega_arith)]; exact nv)
    simp only [Entry.failure, Bool.false_eq_true, ↓reduceIte]
    refine wp_mov (op2_imm (by decide)) fun t₃ v₃ => WP.block_nil ?_
    refine finish_ok (E₂.ws.of_upd v₃ (by decide)) (by omega_arith) (fun i hi => by rw [v₃.mem]; exact E₂.saved i hi)
      (v₃.sp.trans E₂.sp) fun u A r0 M => ⟨A, ?_⟩
    show (BitVec.setWidth 32 (u.gpr .r1 ++ u.gpr .r0)).toNat = _
    rw [BitVec.setWidth_append_eq_right, r0, v₃.gpr, rej]
    rfl
  · have valid : shapeValid _ _ := Classical.not_not.mp (of_decide_eq_false (Z ▸ hf))
    have hm : maskW (State.addr (arg s 4)) t₂ = BitVec.allOnes 32 := by
      rw [M]; unfold mask32; split
      · rfl
      · contradiction
    obtain ⟨Ip, Iq, Ig, Iy⟩ := verifyKeyIn h rfl rfl E₂
    have Ir := verifySigIn h rfl rfl E₂
    have Is := verifySigSIn h rfl rfl E₂
    have Id := verifyDigestIn h rfl rfl E₂ (Nat.min_le_left (arg s 3).toNat (qWidth (Spec.Dsa.decodeBE
      (Spec.Rsa.bytesAt s.mem (State.addr (s.gpr .r0) + BitVec.ofNat 64 (s.gpr .r2).toNat) (s.gpr .r3).toNat))))
    have hc : countValue (State.addr (arg s 4)) t₂ Core.digestPrefix = min (arg s 3).toNat (qWidth
        (Spec.Dsa.decodeBE (Spec.Rsa.bytesAt s.mem
          (State.addr (s.gpr .r0) + BitVec.ofNat 64 (s.gpr .r2).toNat) (s.gpr .r3).toNat))) := by
      refine D₂.trans ?_
      rw [E₁.field (d := 108) (v := arg s 3) (by simp)]
    rw [VG.Proof.Dsa.bytesAt_prefix, qWidth_of_shape valid] at Id
    rw [qWidth_of_shape valid] at hc
    obtain ⟨hP, hPo, hQ, hQo⟩ := shape_bounds valid
    refine WP.mono (prevBody_ok ⟨E₂.ws, by omega_arith, wp, wq, qp, q32⟩ Ip Iq Ig Iy Ir Is Id hc hP hPo hQ hQo hm
      checks.2) fun t₃ ⟨Z₃, Rn₃⟩ => ?_
    have E₃ := E₂.keep fok Rn₃.rest (by decide) Rn₃.mem (fun r hr => by
      simp only [runRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> simp only <;> omega_arith)
    have e := verifyBytes_eq s.mem (State.addr (arg s 0))
        (Spec.Rsa.bytesAt s.mem (State.addr (arg s 2)) (arg s 3).toNat) hv valid keyLen (verifyKey _ _ (by omega_arith))
    rw [← hs1] at e
    refine finish_ok E₃.ws (by omega_arith) E₃.saved E₃.sp fun u A r0 M => ⟨A, ?_⟩
    show (BitVec.setWidth 32 (u.gpr .r1 ++ u.gpr .r0)).toNat = _
    rw [BitVec.setWidth_append_eq_right, r0, Z₃, show verifyRes s = _ from e]
    split <;> simp_all

end VG.Proof.Dsa.Arm

end

end

-- separate module: the constant-time proofs cost more than their imports, and the
-- satisfiability witnesses of `PrevalidatedVerified.lean` should not re-check them.

/-!
# DSA public-key validation and prevalidated verification on 32-bit ARM: constant time

Validation's inputs are all public: as the domain check's
(`GenerateCheckCT.lean`), two runs with the same arguments and key compute on
the same values, through the same pointers. The prevalidated verifier leaks
what the verifier does (`VerifyCT.lean`): the key and the result.
-/

@[expose] public section

namespace VG.Proof.Dsa.Arm

open VG VG.Arm VG.Impl.Mont.Arm VG.Impl.Mont.Arm.Dynamic VG.Proof.Mont VG.Proof.Mont.Arm VG.Proof.Mont.Arm.Dyn
open VG.Impl.Dsa.Arm VG.Impl.Dsa.Layout
open VG.Proof.X25519.Arm (Rest eval_eq)
open VG.Proof.Ecdsa.Arm (mask32)

variable {umaal : Bool}

/-! ## Validation -/

/-- The key's operands. -/
def validateIns (pLen qLen : Nat) : List (Pointer × Nat) :=
  [(.input .p, pLen), (.input .q, qLen), (.input .g, pLen), (.input .y, pLen)]

/-- Their values. -/
def validateVal (s : State) : Pointer → Nat
  | .input .p => Spec.Dsa.decodeBE (Spec.Rsa.bytesAt s.mem (State.addr (s.gpr .r0)) (s.gpr .r2).toNat)
  | .input .q => Spec.Dsa.decodeBE (Spec.Rsa.bytesAt s.mem (State.addr (s.gpr .r0) + BitVec.ofNat 64 (s.gpr .r2).toNat)
      (s.gpr .r3).toNat)
  | .input .g => Spec.Dsa.decodeBE (Spec.Rsa.bytesAt s.mem
      (State.addr (s.gpr .r0) + BitVec.ofNat 64 ((s.gpr .r2).toNat + (s.gpr .r3).toNat)) (s.gpr .r2).toNat)
  | .input .y => Spec.Dsa.decodeBE (Spec.Rsa.bytesAt s.mem
      (State.addr (s.gpr .r0) + BitVec.ofNat 64 (2 * (s.gpr .r2).toNat + (s.gpr .r3).toNat)) (s.gpr .r2).toNat)
  | _ => 0

theorem validateCtx {s t : State} {base : Addr} {size : Nat} (h : validatePre s)
    (hb : State.addr (arg s 0) = base) (hsz : (arg s 1).toNat * 8 = size)
    (E : Env s base size (checkFields s) t) :
    Ctx base size (s.gpr .r2).toNat (s.gpr .r3).toNat (((s.gpr .r2).toNat + 7) / 8) (((s.gpr .r3).toNat + 7) / 8)
      (validateIns (s.gpr .r2).toNat (s.gpr .r3).toNat) (validateVal s) t := by
  have hv := h.2.2.2.2.2.2.2.1
  have hsw := h.2.2.2.2.2.2.2.2.2
  obtain ⟨wp, wq, qp, q32, q0, p128⟩ := width_of hv
  have v := hv
  unfold Spec.Dsa.lengthsValid at v
  obtain big : 15712 < size := by rw [← hsz]; unfold Spec.Dsa.scratchWords at hsw; omega_using [hsw, p128]
  obtain ⟨Ip, Iq, Ig, Iy⟩ := validateIn h hb hsz E
  refine ⟨⟨E.ws, big, wp, wq, qp, q32⟩, fun i hi => ?_⟩
  simp only [validateIns, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact Ip
  · exact Iq
  · exact Ig
  · exact Iy

theorem validatePtrs {s t : State} {base : Addr} {size pLen qLen : Nat} (E : Env s base size (checkFields s) t) :
    ∀ i ∈ validateIns pLen qLen, pointerValue base t i.1 =
      match i.1 with
      | .input .p => s.gpr .r0
      | .input .q => s.gpr .r0 + s.gpr .r2
      | .input .g => s.gpr .r0 + s.gpr .r2 + s.gpr .r3
      | _ => s.gpr .r0 + s.gpr .r2 + s.gpr .r3 + s.gpr .r2 := by
  intro i hi
  simp only [validateIns, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact E.field (d := 64) (v := s.gpr .r0) (by simp)
  · exact E.field (d := 68) (v := s.gpr .r0 + s.gpr .r2) (by simp)
  · exact E.field (d := 72) (v := s.gpr .r0 + s.gpr .r2 + s.gpr .r3) (by simp)
  · exact E.field (d := 76) (v := s.gpr .r0 + s.gpr .r2 + s.gpr .r3 + s.gpr .r2) (by simp)

/-- The key's bytes at an offset, the same in two runs that leak the same. -/
theorem validate_bytes {s₁ s₂ : State} (h₁ : validatePre s₁) (hl : validateLeak s₁ = validateLeak s₂)
    (hr0 : s₁.gpr .r0 = s₂.gpr .r0) (hr1 : s₁.gpr .r1 = s₂.gpr .r1) (hr2 : s₁.gpr .r2 = s₂.gpr .r2)
    (hr3 : s₁.gpr .r3 = s₂.gpr .r3) {o l : Nat} (hol : o + l ≤ (s₁.gpr .r1).toNat) :
    Spec.Rsa.bytesAt s₁.mem (State.addr (s₁.gpr .r0) + BitVec.ofNat 64 o) l =
      Spec.Rsa.bytesAt s₂.mem (State.addr (s₁.gpr .r0) + BitVec.ofNat 64 o) l := by
  have r1 := h₁.2.2.2.2.2.2.2.2.1
  simp only [validateLeak, validateKey, Spec.Dsa.publicBytesLeak] at hl
  rw [← hr0, ← hr1, ← hr2, ← hr3] at hl
  obtain E := List.map_inj_right (fun x y h => BitVec.eq_of_toNat_eq h) |>.mp hl
  rw [← VG.Proof.Dsa.bytesAt_prefix, ← VG.Proof.Dsa.bytesAt_prefix,
    show min (s₁.gpr .r1).toNat (3 * (s₁.gpr .r2).toNat + (s₁.gpr .r3).toNat) = (s₁.gpr .r1).toNat by omega_using [r1]] at E
  rw [← VG.Proof.Dsa.bytesAt_slice _ _ hol, ← VG.Proof.Dsa.bytesAt_slice _ _ hol, E]

theorem validate_constantTime : ConstantTime isa validateArm.pre validateArm.pub (Prevalidated.validate umaal) := by
  refine SameTrace.constantTime fun s₁ s₂ h₁ h₂ pub => ?_
  obtain ⟨hsp, hl, hr0, hr1, hr2, hr3, ha⟩ := pub
  obtain a0 := ha 0 (by decide)
  obtain a1 := ha 1 (by decide)
  obtain ⟨sp₁, rd₁, wr₁, _, dSA₁, _, sb₁, hv, hpl, hsw⟩ := id h₁
  obtain ⟨sp₂, rd₂, wr₂, _, dSA₂, _, sb₂, hv₂, _, hsw₂⟩ := id h₂
  have v := hv
  unfold Spec.Dsa.lengthsValid at v
  obtain hs16 : 128 * (s₁.gpr .r2).toNat ≤ (arg s₁ 1).toNat * 8 := by unfold Spec.Dsa.scratchWords at hsw; omega_using [hsw]
  obtain ⟨wp, wq, qp, q32, q0, p128⟩ := width_of hv
  obtain hb₂ : State.addr (arg s₂ 0) = State.addr (arg s₁ 0) := by rw [a0]
  obtain hz₂ : (arg s₂ 1).toNat * 8 = (arg s₁ 1).toNat * 8 := by rw [a1]
  simp only [Prevalidated.validate, Core.sequence, List.foldr]
  refine SameTrace.seq (SameTrace.of_relCT (entry_relCT 8 _ rfl) (agree_args (n := 2) hsp (by omega_using [sp₁]) ha
      (fun r hr => by
        rw [wr₁] at hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        subst hr; exact dSA₁.symm)
      (fun r hr => by
        rw [wr₂] at hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        subst hr; exact dSA₂.symm)))
    (WP.mono (checkEntry_of sp₁ (by rw [rd₁]; simp) wr₁ sb₁ hv hsw) fun u I => Env.of_installed I (by omega_using [hr2, a0, a1, sb₁, hpl, hsw, sb₂, hsw₂, v, hs16, qp, p128, hz₂]))
    (WP.mono (checkEntry_of sp₂ (by rw [rd₂]; simp) wr₂ sb₂ hv₂ hsw₂) fun u I => by
      obtain E := Env.of_installed I (by rw [hz₂]; omega_using [hr2, a0, a1, sb₁, hpl, hsw, sb₂, hsw₂, v, hs16, qp, p128, hz₂])
      rwa [hb₂, hz₂] at E)
    fun u₁ u₂ E₁ E₂ => ?_
  refine genDispatch_trace (Prevalidated.validateSized umaal) _ E₁.ws E₂.ws (by omega_using [hr2, a0, a1, sb₁, hpl, hsw, sb₂, hsw₂, v, hs16, qp, p128, hz₂]) (by omega_using [hr2, a0, a1, sb₁, hpl, hsw, sb₂, hsw₂, v, hs16, qp, p128, hz₂]) (genWidths_mem hv)
    (by decide) (by rw [E₁.field (d := 100) (v := s₁.gpr .r2) (by simp)])
    (by rw [E₁.field (d := 104) (v := s₁.gpr .r3) (by simp)])
    (by rw [E₂.field (d := 100) (v := s₂.gpr .r2) (by simp), hr2])
    (by rw [E₂.field (d := 104) (v := s₂.gpr .r3) (by simp), hr3])
    fun t₁ t₂ R₁ M₁ R₂ M₂ => ?_
  obtain F₁ := E₁.of_mem R₁ (by decide) M₁
  obtain F₂ := E₂.of_mem R₂ (by decide) M₂
  obtain hz : 12016 ≤ (arg s₁ 1).toNat * 8 := by omega_using [hr2, a0, a1, sb₁, hpl, hsw, sb₂, hsw₂, v, hs16, qp, p128, hz₂]
  obtain C₁ := validateCtx h₁ rfl rfl F₁
  obtain C₂ := validateCtx h₂ hb₂ hz₂ F₂
  rw [← hr2, ← hr3] at C₂
  obtain pe : ∀ {u₁ u₂ : State} (G₁ : Env s₁ (State.addr (arg s₁ 0)) ((arg s₁ 1).toNat * 8) (checkFields s₁) u₁)
      (G₂ : Env s₂ (State.addr (arg s₁ 0)) ((arg s₁ 1).toNat * 8) (checkFields s₂) u₂),
      ∀ i ∈ validateIns (s₁.gpr .r2).toNat (s₁.gpr .r3).toNat, PtrEq (State.addr (arg s₁ 0)) u₁ u₂ i.1 := by
    intro u₁ u₂ G₁ G₂ i hi
    unfold PtrEq
    rw [validatePtrs G₁ i hi, validatePtrs (pLen := (s₁.gpr .r2).toNat) (qLen := (s₁.gpr .r3).toNat) G₂ i hi,
      hr0, hr2, hr3]
  -- Both runs see the same key.
  obtain key := fun {o l : Nat} (h : o + l ≤ (s₁.gpr .r1).toNat) =>
    validate_bytes h₁ hl hr0 hr1 hr2 hr3 (o := o) (l := l) h
  obtain Vp : validateVal s₂ (.input .p) = validateVal s₁ (.input .p) := by
    obtain k := key (o := 0) (l := (s₁.gpr .r2).toNat) (by omega_using [hpl])
    rw [BitVec.add_zero] at k
    simp only [validateVal]; rw [← hr0, ← hr2, k]
  obtain Vq : validateVal s₂ (.input .q) = validateVal s₁ (.input .q) := by
    simp only [validateVal]; rw [← hr0, ← hr2, ← hr3, key (by omega_using [hpl])]
  obtain mp : (.input .p, (s₁.gpr .r2).toNat) ∈ validateIns (s₁.gpr .r2).toNat (s₁.gpr .r3).toNat := by
    simp [validateIns]
  obtain mq : (.input .q, (s₁.gpr .r3).toNat) ∈ validateIns (s₁.gpr .r2).toNat (s₁.gpr .r3).toNat := by
    simp [validateIns]
  obtain mg : (.input .g, (s₁.gpr .r2).toNat) ∈ validateIns (s₁.gpr .r2).toNat (s₁.gpr .r3).toNat := by
    simp [validateIns]
  obtain my : (.input .y, (s₁.gpr .r2).toNat) ∈ validateIns (s₁.gpr .r2).toNat (s₁.gpr .r3).toNat := by
    simp [validateIns]
  obtain Pe : operand (State.addr (arg s₁ 0)) t₁ (.input .p) (s₁.gpr .r2).toNat =
      operand (State.addr (arg s₁ 0)) t₂ (.input .p) (s₁.gpr .r2).toNat := by
    rw [(C₁.inp mp).value, (C₂.inp mp).value, Vp]
  obtain Qe : operand (State.addr (arg s₁ 0)) t₁ (.input .q) (s₁.gpr .r3).toNat =
      operand (State.addr (arg s₁ 0)) t₂ (.input .q) (s₁.gpr .r3).toNat := by
    rw [(C₁.inp mq).value, (C₂.inp mq).value, Vq]
  unfold Prevalidated.validateSized
  refine SameTrace.assoc_left (SameTrace.seq (check_trace F₁.ws F₂.ws hz hz wp wq (C₁.inp mp).toReady
      (C₂.inp mp).toReady (C₁.inp mq).toReady (C₂.inp mq).toReady (pe F₁ F₂ _ mp) (pe F₁ F₂ _ mq))
    (check_ok F₁.ws hz wp wq (C₁.inp mp).toReady (C₁.inp mq).toReady rfl rfl)
    (check_ok F₂.ws hz wp wq (C₂.inp mp).toReady (C₂.inp mq).toReady rfl rfl)
    fun v₁ v₂ ⟨Z₁, K₁, _, S₁, O₁⟩ ⟨Z₂, K₂, _, S₂, O₂⟩ => ?_)
  obtain kee : ∀ r ∈ shapeRanges, r.1 + r.2 ≤ (arg s₁ 1).toNat * 8 ∧
      (r.1 + r.2 ≤ 64 ∨ 164 ≤ r.1 ∨ (112 ≤ r.1 ∧ r.1 + r.2 ≤ 128)) := fun r hr => by
    simp only [shapeRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simp only <;> omega_using [hz]
  obtain G₁ := F₁.keep (checkFields_ok s₁) S₁ (by decide) O₁ kee
  obtain G₂ := F₂.keep (checkFields_ok s₂) S₂ (by decide) O₂ kee
  refine SameTrace.seq_ite (by rw [eval_eq, eval_eq, Z₁, Z₂, Pe, Qe]) (fun _ => ?_) (fun hf => ?_)
  · exact SameTrace.of_relCT (RelCT.seq (block_relCT_T0 _ rfl) (RelCT.seq (block_relCT_T0 _ rfl)
      (RelCT.block_nil (Q := fun _ _ => True) fun _ _ _ => trivial))) (agree0 G₁.ws G₂.ws)
  · have valid : shapeValid (operand (State.addr (arg s₁ 0)) t₁ (.input .p) (s₁.gpr .r2).toNat)
        (operand (State.addr (arg s₁ 0)) t₁ (.input .q) (s₁.gpr .r3).toNat) := by
      rw [eval_eq, Z₁] at hf
      exact Classical.not_not.mp (of_decide_eq_false (Option.some.inj hf))
    rw [(C₁.inp mp).value, (C₁.inp mq).value] at valid
    obtain B₁ := shape_bounds valid
    obtain Dm₁ : DomainOk (validateVal s₁ (.input .p)) (validateVal s₁ (.input .q)) :=
      ⟨B₁.1, B₁.2.1, B₁.2.2.1, B₁.2.2.2⟩
    obtain Dm₂ : DomainOk (validateVal s₂ (.input .p)) (validateVal s₂ (.input .q)) := by rw [Vp, Vq]; exact Dm₁
    obtain D₁ := validateCtx h₁ rfl rfl G₁
    obtain D₂ := validateCtx h₂ hb₂ hz₂ G₂
    rw [← hr2, ← hr3] at D₂
    obtain X : Pair (State.addr (arg s₁ 0)) ((arg s₁ 1).toNat * 8) ((arg s₁ 1).toNat * 8) (s₁.gpr .r2).toNat
        (s₁.gpr .r3).toNat (((s₁.gpr .r2).toNat + 7) / 8) (((s₁.gpr .r3).toNat + 7) / 8)
        (validateIns (s₁.gpr .r2).toNat (s₁.gpr .r3).toNat) (validateVal s₁) (validateVal s₂) v₁ v₂ :=
      ⟨D₁, D₂, pe G₁ G₂, Vp.symm, Vq.symm⟩
    exact SameTrace.assoc_left (SameTrace.seq (PublicValidation.call_trace X mp mq mg my Dm₁ Dm₂)
      (PublicValidation.call_ok X.C₁.S (X.C₁.inp mp) (X.C₁.inp mq) (X.C₁.inp mg) (X.C₁.inp my)
        Dm₁.hP Dm₁.hPo Dm₁.hQ Dm₁.hQo)
      (PublicValidation.call_ok X.C₂.S (X.C₂.inp mp) (X.C₂.inp mq) (X.C₂.inp mg) (X.C₂.inp my)
        Dm₂.hP Dm₂.hPo Dm₂.hQ Dm₂.hQo)
      fun w₁ w₂ ⟨_, _, Rn₁⟩ ⟨_, _, Rn₂⟩ => SameTrace.of_relCT (RelCT.seq result_relCT
        (RelCT.seq (block_relCT_T0 _ rfl) (RelCT.block_nil (Q := fun _ _ => True) fun _ _ _ => trivial)))
        (agree0 (G₁.ws.of_rest Rn₁.rest (by decide)) (G₂.ws.of_rest Rn₂.rest (by decide))))

/-! ## Prevalidated verification -/

theorem scalarsInline_trace {base : Addr} {size₁ size₂ pLen qLen nP nQ c : Nat} {ins : List (Pointer × Nat)}
    {val₁ val₂ : Pointer → Nat} {s₁ s₂ : State} (X : Pair base size₁ size₂ pLen qLen nP nQ ins val₁ val₂ s₁ s₂)
    (mq : (.input .q, qLen) ∈ ins) (mr : (.input .signature, qLen) ∈ ins) (ms : (.signatureS, qLen) ∈ ins)
    (md : (.input .digest, c) ∈ ins)
    (hc₁ : countValue base s₁ Core.digestPrefix = c) (hc₂ : countValue base s₂ Core.digestPrefix = c)
    (D₁ : DomainOk (val₁ (.input .p)) (val₁ (.input .q))) (D₂ : DomainOk (val₂ (.input .p)) (val₂ (.input .q))) :
    SameTrace isa (Prevalidated.scalarsInline umaal qLen) s₁ s₂ := by
  obtain ⟨q4, qp, p384, q32, pw, qw⟩ := X.C₁.S.lens
  have b₁ := X.C₁.S.big
  have b₂ := X.C₂.S.big
  have L2 : Impl.Dsa.Layout.qMinusTwo = 14912 := rfl
  obtain ho : 12016 ≤ Impl.Dsa.Layout.qMinusTwo ∧ Impl.Dsa.Layout.qMinusTwo + qLen ≤ 15712 := by omega_using [q32, L2]
  have hQ₁ := D₁.hQ
  have hQ₂ := D₂.hQ
  unfold Prevalidated.scalarsInline Core.sequence
  dsimp only [List.foldr]
  -- q − 2
  refine SameTrace.seq (minus_trace (amount := 2) (output := Impl.Dsa.Layout.qMinusTwo)
      (X.C₁.opPre mq X.C₁.S.wq (by omega_using [hQ₁]) D₁.hQo) (X.C₂.opPre mq X.C₁.S.wq (by omega_using [hQ₂]) D₂.hQo) (X.E _ mq))
    (minus_ok (output := Impl.Dsa.Layout.qMinusTwo) X.C₁.S.ws (by omega_using [b₁]) X.C₁.S.wq (X.C₁.inp mq).toReady
      (X.C₁.inp mq).value (by omega_using [hQ₁]) D₁.hQo (by omega_using [hQ₁]) (by decide) (by decide) (by omega_using [q32, b₁, L2]) (by decide))
    (minus_ok (output := Impl.Dsa.Layout.qMinusTwo) X.C₂.S.ws (by omega_using [b₂]) X.C₁.S.wq (X.C₂.inp mq).toReady
      (X.C₂.inp mq).value (by omega_using [hQ₂]) D₂.hQo (by omega_using [hQ₂]) (by decide) (by decide) (by omega_using [q32, b₂, L2]) (by decide))
    fun u₁ u₂ ⟨_, St₁⟩ ⟨_, St₂⟩ => ?_
  obtain A₁ := St₁.run (.inr ho)
  obtain A₂ := St₂.run (.inr ho)
  obtain X₁ := X.run A₁ A₂
  -- the signature's ranges
  refine SameTrace.assoc_left (SameTrace.seq (range_trace X₁.C₁.S.ws X₁.C₂.S.ws (by omega_arith) (by omega_arith) X.C₁.S.wq
      (X₁.C₁.inp mq).toReady (X₁.C₂.inp mq).toReady (X₁.C₁.inp mr).toReady (X₁.E _ mq) (X₁.E _ mr) false)
    (range_ok X₁.C₁.S.ws (by omega_arith) X.C₁.S.wq (X₁.C₁.inp mq).toReady (X₁.C₁.inp mr).toReady false)
    (range_ok X₁.C₂.S.ws (by omega_arith) X.C₁.S.wq (X₁.C₂.inp mq).toReady (X₁.C₂.inp mr).toReady false)
    fun v₁ v₂ ⟨_, Sa₁⟩ ⟨_, Sa₂⟩ => ?_)
  obtain R₁ := Sa₁.run (.inl ⟨rfl, rfl⟩)
  obtain R₂ := Sa₂.run (.inl ⟨rfl, rfl⟩)
  obtain X₂ := X₁.run R₁ R₂
  refine SameTrace.seq (range_trace X₂.C₁.S.ws X₂.C₂.S.ws (by omega_arith) (by omega_arith) X.C₁.S.wq
      (X₂.C₁.inp mq).toReady (X₂.C₂.inp mq).toReady (X₂.C₁.inp ms).toReady (X₂.E _ mq) (X₂.E _ ms) false)
    (range_ok X₂.C₁.S.ws (by omega_arith) X.C₁.S.wq (X₂.C₁.inp mq).toReady (X₂.C₁.inp ms).toReady false)
    (range_ok X₂.C₂.S.ws (by omega_arith) X.C₁.S.wq (X₂.C₂.inp mq).toReady (X₂.C₂.inp ms).toReady false)
    fun w₁ w₂ ⟨_, Sb₁⟩ ⟨_, Sb₂⟩ => ?_
  obtain R₁' := Sb₁.run (.inl ⟨rfl, rfl⟩)
  obtain R₂' := Sb₂.run (.inl ⟨rfl, rfl⟩)
  obtain X₃ := X₂.run R₁' R₂'
  obtain c₁ := (((countValue_run R₁').trans (countValue_run R₁)).trans (countValue_run A₁)).trans hc₁
  obtain c₂ := (((countValue_run R₂').trans (countValue_run R₂)).trans (countValue_run A₂)).trans hc₂
  -- u₁ and u₂
  exact SameTrace.seq (verifyScalars_trace X₃ mq mr ms md c₁ c₂ D₁ D₂)
    (verifyScalars_ok X₃.C₁.S (X₃.C₁.inp mq) (X₃.C₁.inp mr) (X₃.C₁.inp ms) (X₃.C₁.inp md) c₁ rfl D₁.hQ D₁.hQo)
    (verifyScalars_ok X₃.C₂.S (X₃.C₂.inp mq) (X₃.C₂.inp mr) (X₃.C₂.inp ms) (X₃.C₂.inp md) c₂ rfl D₂.hQ D₂.hQo)
    fun _ _ _ _ => SameTrace.block_nil

/-- The operands of `vg_dsa_verify_scalars_{q_len}`. -/
def scalarIns (qLen c : Nat) : List (Pointer × Nat) :=
  [(.input .q, qLen), (.input .signature, qLen), (.signatureS, qLen), (.input .digest, c)]

theorem scalarIns_nonlocal {qLen c : Nat} : ∀ i ∈ scalarIns qLen c, ∀ o, i.1 ≠ .local o := by
  intro i hi o
  simp only [scalarIns, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl <;> exact fun h => nomatch h

theorem scalarsBody_trace {s₁ s₂ : State} {base : Addr} {size₁ size₂ pLen qLen nP nQ c : Nat}
    {val₁ val₂ : Pointer → Nat}
    (E₁ : Pow.Entry s₁ base size₁) (E₂ : Pow.Entry s₂ base size₂)
    (b₁ : 15712 < size₁) (b₂ : 15712 < size₂)
    (wp : Width pLen nP) (wq : Width qLen nQ) (qp : qLen ≤ pLen) (q32 : qLen ≤ 32)
    (I₁ : ∀ i ∈ scalarIns qLen c, Input s₁ base size₁ i.1 i.2 (val₁ i.1))
    (I₂ : ∀ i ∈ scalarIns qLen c, Input s₂ base size₂ i.1 i.2 (val₂ i.1))
    (PE : ∀ i ∈ scalarIns qLen c, PtrEq base s₁ s₂ i.1)
    (hc₁ : countValue base s₁ Core.digestPrefix = c) (hc₂ : countValue base s₂ Core.digestPrefix = c)
    (D₁ : DomainOk (val₁ (.input .p)) (val₁ (.input .q)))
    (D₂ : DomainOk (val₂ (.input .p)) (val₂ (.input .q)))
    (eP : val₁ (.input .p) = val₂ (.input .p)) (eQ : val₁ (.input .q) = val₂ (.input .q)) :
    SameTrace isa (Prevalidated.scalarsBody umaal qLen) s₁ s₂ := by
  have R0 : s₁.gpr .r0 = s₂.gpr .r0 := by
    apply BitVec.eq_of_toNat_eq
    have H := E₁.wb.trans E₂.wb.symm
    have H' := congrArg BitVec.toNat H
    simpa only [VG.Proof.X25519.Arm.addr_toNat] using H'
  have hO : ∀ r ∈ Pow.words PublicValidation.slots, r.1 + r.2 ≤ 64 ∨ 116 ≤ r.1 := by decide
  -- what the saves keep, in each run
  have save : ∀ {s : State} {size : Nat} {val : Pointer → Nat}, Pow.Entry s base size → 204 ≤ size →
      (∀ i ∈ scalarIns qLen c, Input s base size i.1 i.2 (val i.1)) →
      WP isa (.block PublicValidation.save) s fun t => Ws t base size ∧
        (∀ i ∈ scalarIns qLen c, Input t base size i.1 i.2 (val i.1)) ∧
        (∀ i ∈ scalarIns qLen c, pointerValue base t i.1 = pointerValue base s i.1) ∧
        countValue base t Core.digestPrefix = countValue base s Core.digestPrefix := by
    intro s size val E big I
    unfold PublicValidation.save
    refine VG.Proof.X25519.Arm.wp_mov (VG.Proof.X25519.Arm.op2_reg s .r0) fun s₁ U => ?_
    have W : Ws s₁ base size := ⟨by rw [U.gpr]; exact E.wb, U.wr ▸ E.wr, E.nowrap⟩
    refine WP.mono (Pow.stores_ok PublicValidation.slots W (PublicValidation.slots_fit big) (by unfold Pow.Apart; decide))
      fun t ⟨_, O, R⟩ => ⟨W.of_rest R (by decide),
        fun i hi => PublicValidation.input_stores (input_mem' (scalarIns_nonlocal i hi) (I i hi) U.mem U.rd U.wr) R O,
        fun i hi => (pointerValue_keep (R.gpr .r12 (by decide)) O hO (I i hi).ok).trans
          (pointerValue_mem (scalarIns_nonlocal i hi) U.mem),
        (countValue_keep O hO (by simp only [CountOk, Core.digestPrefix]; decide)).trans (countValue_mem U.mem)⟩
  unfold Prevalidated.scalarsBody
  refine SameTrace.seq (SameTrace.of_relCT
    (relCT_of_check (τ := Taint.ofRegs [.r0]) (σ := wsT false false) (h := .block []) (by decide))
    (Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_singleton] at hr
      subst r
      exact R0))
    (save E₁ (by omega_using [b₁]) I₁) (save E₂ (by omega_using [b₂]) I₂) fun t₁ t₂ ⟨W₁, J₁, P₁, C₁⟩ ⟨W₂, J₂, P₂, C₂⟩ => ?_
  have X : Pair base size₁ size₂ pLen qLen nP nQ (scalarIns qLen c) val₁ val₂ t₁ t₂ :=
    ⟨⟨⟨W₁, b₁, wp, wq, qp, q32⟩, J₁⟩, ⟨⟨W₂, b₂, wp, wq, qp, q32⟩, J₂⟩,
      fun i hi => by unfold PtrEq; rw [P₁ i hi, P₂ i hi]; exact PE i hi, eP, eQ⟩
  have mq : (.input .q, qLen) ∈ scalarIns qLen c := by simp [scalarIns]
  have mr : (.input .signature, qLen) ∈ scalarIns qLen c := by simp [scalarIns]
  have ms : (.signatureS, qLen) ∈ scalarIns qLen c := by simp [scalarIns]
  have md : (.input .digest, c) ∈ scalarIns qLen c := by simp [scalarIns]
  refine SameTrace.seq (scalarsInline_trace X mq mr ms md (C₁.trans hc₁) (C₂.trans hc₂) D₁ D₂)
    (scalarsInline_ok X.C₁.S (X.C₁.inp mq) (X.C₁.inp mr) (X.C₁.inp ms) (X.C₁.inp md) (C₁.trans hc₁) D₁.hQ D₁.hQo)
    (scalarsInline_ok X.C₂.S (X.C₂.inp mq) (X.C₂.inp mr) (X.C₂.inp ms) (X.C₂.inp md) (C₂.trans hc₂) D₂.hQ D₂.hQo)
    fun u₁ u₂ ⟨_, R₁⟩ ⟨_, R₂⟩ => ?_
  exact SameTrace.of_relCT
    (relCT_of_check (τ := wsT false false) (σ := Taint.ofRegs []) (h := .block []) (by decide))
    (Taint.agree_ofRegs fun r hr => by
      simp only [wsRegs, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.mem_singleton] at hr
      subst r
      exact Ws.r12_eq (R₁.ws W₁) (R₂.ws W₂))

theorem scalarsCall_trace {base : Addr} {size₁ size₂ pLen qLen nP nQ c : Nat} {ins : List (Pointer × Nat)}
    {val₁ val₂ : Pointer → Nat} {s₁ s₂ : State} (X : Pair base size₁ size₂ pLen qLen nP nQ ins val₁ val₂ s₁ s₂)
    (mq : (.input .q, qLen) ∈ ins) (mr : (.input .signature, qLen) ∈ ins) (ms : (.signatureS, qLen) ∈ ins)
    (md : (.input .digest, c) ∈ ins)
    (hc₁ : countValue base s₁ Core.digestPrefix = c) (hc₂ : countValue base s₂ Core.digestPrefix = c)
    (D₁ : DomainOk (val₁ (.input .p)) (val₁ (.input .q))) (D₂ : DomainOk (val₂ (.input .p)) (val₂ (.input .q))) :
    SameTrace isa (Prevalidated.scalarsCall umaal qLen) s₁ s₂ := by
  have w₁ := X.C₁.S.ws
  have w₂ := X.C₂.S.ws
  unfold Prevalidated.scalarsCall
  refine SameTrace.seq (SameTrace.of_relCT
      (relCT_of_check (τ := wsT false false) (σ := Taint.ofRegs []) (h := .block []) (by decide))
      (Taint.agree_ofRegs fun r hr => by
        simp only [wsRegs, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.mem_singleton] at hr
        subst r; exact Ws.r12_eq w₁ w₂))
    scalarsHead_ok scalarsHead_ok fun u₁ u₂ ⟨_, h0₁, R₁, M₁⟩ ⟨_, h0₂, R₂, M₂⟩ => ?_
  have E₁ : Pow.Entry u₁.callEntry base size₁ :=
    ⟨by rw [State.callEntry_gpr _ (by decide), h0₁, w₁.wb], by rw [State.callEntry_wr, R₁.wr]; exact w₁.wr, w₁.nowrap⟩
  have E₂ : Pow.Entry u₂.callEntry base size₂ :=
    ⟨by rw [State.callEntry_gpr _ (by decide), h0₂, w₂.wb], by rw [State.callEntry_wr, R₂.wr]; exact w₂.wr, w₂.nowrap⟩
  have subset : ∀ i ∈ scalarIns qLen c, i ∈ ins := by
    intro i hi
    simp only [scalarIns, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> with_reducible assumption
  have I₁ : ∀ i ∈ scalarIns qLen c, Input u₁.callEntry base size₁ i.1 i.2 (val₁ i.1) :=
    fun i hi => input_mem' (scalarIns_nonlocal i hi) (X.C₁.I i (subset i hi)) M₁ R₁.rd R₁.wr
  have I₂ : ∀ i ∈ scalarIns qLen c, Input u₂.callEntry base size₂ i.1 i.2 (val₂ i.1) :=
    fun i hi => input_mem' (scalarIns_nonlocal i hi) (X.C₂.I i (subset i hi)) M₂ R₂.rd R₂.wr
  have PE : ∀ i ∈ scalarIns qLen c, PtrEq base u₁.callEntry u₂.callEntry i.1 := fun i hi => by
    unfold PtrEq
    rw [pointerValue_mem (scalarIns_nonlocal i hi) (show u₁.callEntry.mem = s₁.mem from M₁),
      pointerValue_mem (scalarIns_nonlocal i hi) (show u₂.callEntry.mem = s₂.mem from M₂)]
    exact X.E i (subset i hi)
  have T := scalarsBody_trace (umaal := umaal) E₁ E₂ X.C₁.S.big X.C₂.S.big X.C₁.S.wp X.C₁.S.wq X.C₁.S.qp X.C₁.S.q32
    I₁ I₂ PE ((countValue_mem (show u₁.callEntry.mem = s₁.mem from M₁)).trans hc₁)
    ((countValue_mem (show u₂.callEntry.mem = s₂.mem from M₂)).trans hc₂) D₁ D₂ X.P X.Q
  intro tr₁ tr₂ t₁ t₂ Ex₁ Ex₂
  cases Ex₁ with
  | seq C₁ B₁ =>
    cases Ex₂ with
    | seq C₂ B₂ =>
      cases C₁ with
      | call A₁ H₁ Ret₁ =>
        cases C₂ with
        | call A₂ H₂ Ret₂ =>
          rw [call_callEntry, Option.some.injEq] at A₁ A₂
          subst A₁; subst A₂
          have HT := T _ _ _ _ H₁ H₂
          have BT := SameTrace.of_relCT
            (relCT_of_check (τ := Taint.ofRegs []) (σ := Taint.ofRegs []) (h := .block []) (by decide))
            (Taint.agree_ofRegs fun _ h => nomatch h) _ _ _ _ B₁ B₂
          simp only [List.map_nil, List.nil_append, List.append_nil, HT, BT]

theorem scalars_trace {base : Addr} {size₁ size₂ pLen qLen nP nQ c : Nat} {ins : List (Pointer × Nat)}
    {val₁ val₂ : Pointer → Nat} {s₁ s₂ : State} (X : Pair base size₁ size₂ pLen qLen nP nQ ins val₁ val₂ s₁ s₂)
    (mq : (.input .q, qLen) ∈ ins) (mr : (.input .signature, qLen) ∈ ins) (ms : (.signatureS, qLen) ∈ ins)
    (md : (.input .digest, c) ∈ ins)
    (hc₁ : countValue base s₁ Core.digestPrefix = c) (hc₂ : countValue base s₂ Core.digestPrefix = c)
    (D₁ : DomainOk (val₁ (.input .p)) (val₁ (.input .q))) (D₂ : DomainOk (val₂ (.input .p)) (val₂ (.input .q))) :
    SameTrace isa (Prevalidated.scalars umaal qLen) s₁ s₂ := by
  unfold Prevalidated.scalars
  split
  · exact scalarsCall_trace X mq mr ms md hc₁ hc₂ D₁ D₂
  · exact scalarsInline_trace X mq mr ms md hc₁ hc₂ D₁ D₂

theorem prevBody_trace {base : Addr} {size₁ size₂ pLen qLen nP nQ c : Nat} {ins : List (Pointer × Nat)}
    {val₁ val₂ : Pointer → Nat} {s₁ s₂ : State} (X : Pair base size₁ size₂ pLen qLen nP nQ ins val₁ val₂ s₁ s₂)
    (mp : (.input .p, pLen) ∈ ins) (mq : (.input .q, qLen) ∈ ins) (mg : (.input .g, pLen) ∈ ins)
    (my : (.input .y, pLen) ∈ ins) (mr : (.input .signature, qLen) ∈ ins) (ms : (.signatureS, qLen) ∈ ins)
    (md : (.input .digest, c) ∈ ins)
    (hc₁ : countValue base s₁ Core.digestPrefix = c) (hc₂ : countValue base s₂ Core.digestPrefix = c)
    (D₁ : DomainOk (val₁ (.input .p)) (val₁ (.input .q))) (D₂ : DomainOk (val₂ (.input .p)) (val₂ (.input .q))) :
    SameTrace isa (Prevalidated.body umaal pLen qLen) s₁ s₂ := by
  obtain ⟨q4, qp, p384, q32, pw, qw⟩ := X.C₁.S.lens
  have b₁ := X.C₁.S.big
  have b₂ := X.C₂.S.big
  have Lu : Impl.Dsa.Layout.u = 14816 := rfl
  unfold Prevalidated.body Prevalidated.compute Core.sequence
  dsimp only [List.foldr]
  refine SameTrace.assoc_left (SameTrace.seq (scalars_trace X mq mr ms md hc₁ hc₂ D₁ D₂)
    (scalars_ok X.C₁.S (X.C₁.inp mq) (X.C₁.inp mr) (X.C₁.inp ms) (X.C₁.inp md) hc₁ D₁.hQ D₁.hQo)
    (scalars_ok X.C₂.S (X.C₂.inp mq) (X.C₂.inp mr) (X.C₂.inp ms) (X.C₂.inp md) hc₂ D₂.hQ D₂.hQo)
    fun u₁ u₂ ⟨_, R₁⟩ ⟨_, R₂⟩ => ?_)
  obtain X₁ := X.run R₁ R₂
  refine SameTrace.assoc_left (SameTrace.seq (verifyPowers_trace X₁ mp mq mg my D₁ D₂)
    (verifyPowers_ok X₁.C₁.S (X₁.C₁.inp mp) (X₁.C₁.inp mq) (X₁.C₁.inp mg) (X₁.C₁.inp my) rfl rfl
      D₁.hP D₁.hPo D₁.hQ D₁.hQo)
    (verifyPowers_ok X₁.C₂.S (X₁.C₂.inp mp) (X₁.C₂.inp mq) (X₁.C₂.inp mg) (X₁.C₂.inp my) rfl rfl
      D₂.hP D₂.hPo D₂.hQ D₂.hQo)
    fun v₁ v₂ ⟨_, _, B₁⟩ ⟨_, _, B₂⟩ => ?_)
  obtain X₂ := X₁.run B₁ B₂
  refine SameTrace.assoc_left (SameTrace.seq (equalValues_trace X₂.C₁.S.ws X₂.C₂.S.ws (by omega_arith) (by omega_arith)
      X.C₁.S.wq (localReady (o := Impl.Dsa.Layout.u) X₂.C₁.S.ws (by omega_arith) (by omega_arith) (by omega_arith))
      (localReady (o := Impl.Dsa.Layout.u) X₂.C₂.S.ws (by omega_arith) (by omega_arith) (by omega_arith))
      (X₂.C₁.inp mr).toReady (ptrEq_local X₂.C₁.S.ws X₂.C₂.S.ws _) (X₂.E _ mr))
    (equalValues_ok X₂.C₁.S.ws (by omega_arith) X.C₁.S.wq
      (localReady (o := Impl.Dsa.Layout.u) X₂.C₁.S.ws (by omega_arith) (by omega_arith) (by omega_arith)) (X₂.C₁.inp mr).toReady)
    (equalValues_ok X₂.C₂.S.ws (by omega_arith) X.C₁.S.wq
      (localReady (o := Impl.Dsa.Layout.u) X₂.C₂.S.ws (by omega_arith) (by omega_arith) (by omega_arith)) (X₂.C₂.inp mr).toReady)
    fun w₁ w₂ ⟨_, St₁⟩ ⟨_, St₂⟩ => ?_)
  exact SameTrace.nil_seq (SameTrace.of_relCT result_relCT
    (agree0 (St₁.ws X₂.C₁.S.ws) (St₂.ws X₂.C₂.S.ws)))

theorem prevalidated_constantTime : ConstantTime isa prevArm.pre prevArm.pub (Prevalidated.verify umaal) := by
  refine SameTrace.constantTime fun s₁ s₂ h₁' h₂' pub => ?_
  obtain pc₁ := (prevPre_checks h₁').2
  obtain pc₂ := (prevPre_checks h₂').2
  have h₁ := h₁'.1
  have h₂ := h₂'.1
  obtain ⟨hsp, hl, hr0, hr1, hr2, hr3, ha⟩ := pub
  obtain a0 := ha 0 (by decide)
  obtain a2 := ha 2 (by decide)
  obtain a3 := ha 3 (by decide)
  obtain a4 := ha 4 (by decide)
  obtain a5 := ha 5 (by decide)
  obtain ⟨sp₁, _, wr₁, _, _, _, dSA₁, _, _, _, fW₁, hv, r1₁, _, hsw⟩ := id h₁
  obtain ⟨_, _, wr₂, _, _, _, dSA₂, _, _, _, _, _, _, _, _⟩ := id h₂
  have v := hv
  unfold Spec.Dsa.lengthsValid at v
  obtain hs16 : 128 * (s₁.gpr .r2).toNat ≤ (arg s₁ 5).toNat * 8 := by unfold Spec.Dsa.scratchWords at hsw; omega_arith
  obtain ⟨wp, wq, qp, q32, q0, p128⟩ := width_of hv
  obtain hb₂ : State.addr (arg s₂ 4) = State.addr (arg s₁ 4) := by rw [a4]
  obtain hz₂ : (arg s₂ 5).toNat * 8 = (arg s₁ 5).toNat * 8 := by rw [a5]
  simp only [Prevalidated.verify, Core.sequence, List.foldr]
  refine SameTrace.seq (SameTrace.of_relCT (entry_relCT 24 _ rfl) (agree_args (n := 6) hsp (by omega_arith) ha
      (fun r hr => by
        rw [wr₁] at hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        subst hr; exact dSA₁.symm)
      (fun r hr => by
        rw [wr₂] at hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        subst hr; exact dSA₂.symm)))
    (WP.mono (verifyEntry_ok h₁) fun u I => Env.of_installed I (by omega_arith))
    (WP.mono (verifyEntry_ok h₂) fun u I => by
      obtain E := Env.of_installed I (by rw [hz₂]; omega_arith)
      rwa [hb₂, hz₂] at E)
    fun u₁ u₂ E₁ E₂ => ?_
  refine genDispatch_trace (Prevalidated.sized umaal) _ E₁.ws E₂.ws (by omega_arith) (by omega_arith) (genWidths_mem hv)
    (by decide) (by rw [E₁.field (d := 100) (v := s₁.gpr .r2) (by simp)])
    (by rw [E₁.field (d := 104) (v := s₁.gpr .r3) (by simp)])
    (by rw [E₂.field (d := 100) (v := s₂.gpr .r2) (by simp), hr2])
    (by rw [E₂.field (d := 104) (v := s₂.gpr .r3) (by simp), hr3])
    fun t₁ t₂ R₁ M₁ R₂ M₂ => ?_
  obtain F₁ := E₁.of_mem R₁ (by decide) M₁
  obtain F₂ := E₂.of_mem R₂ (by decide) M₂
  obtain hz : 12016 ≤ (arg s₁ 5).toNat * 8 := by omega_arith
  obtain ⟨Ip₁, Iq₁, -, -⟩ := verifyKeyIn h₁ rfl rfl F₁
  obtain ⟨Ip₂, Iq₂, -, -⟩ := verifyKeyIn h₂ hb₂ hz₂ F₂
  obtain Rp₂ : Ready t₂ (State.addr (arg s₁ 4)) (.input .p) (s₁.gpr .r2).toNat := by rw [hr2]; exact Ip₂.toReady
  obtain Rq₂ : Ready t₂ (State.addr (arg s₁ 4)) (.input .q) (s₁.gpr .r3).toNat := by rw [hr3]; exact Iq₂.toReady
  obtain pe : ∀ {u₁ u₂ : State} (G₁ : Env s₁ (State.addr (arg s₁ 4)) ((arg s₁ 5).toNat * 8) (verifyFields s₁) u₁)
      (G₂ : Env s₂ (State.addr (arg s₁ 4)) ((arg s₁ 5).toNat * 8) (verifyFields s₂) u₂) {c : Nat},
      ∀ i ∈ verifyIns (s₁.gpr .r2).toNat (s₁.gpr .r3).toNat c, PtrEq (State.addr (arg s₁ 4)) u₁ u₂ i.1 := by
    intro u₁ u₂ G₁ G₂ c i hi
    unfold PtrEq
    rw [verifyPtrs G₁ i hi, verifyPtrs (pLen := (s₁.gpr .r2).toNat) (qLen := (s₁.gpr .r3).toNat) (c := c) G₂ i hi]
    simp only [verifyIns, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [verifyPtr, hr0, hr2, hr3, a0, a2]
  obtain key := fun {o l : Nat} (h : o + l ≤ 3 * (s₁.gpr .r2).toNat + (s₁.gpr .r3).toNat) =>
    verify_keyBytes h₁ hl hr0 hr1 hr2 hr3 (o := o) (l := l) h
  obtain kp := key (o := 0) (l := (s₁.gpr .r2).toNat) (by omega_arith)
  obtain kq := key (o := (s₁.gpr .r2).toNat) (l := (s₁.gpr .r3).toNat) (by omega_arith)
  rw [BitVec.add_zero] at kp
  obtain Pe : operand (State.addr (arg s₁ 4)) t₁ (.input .p) (s₁.gpr .r2).toNat =
      operand (State.addr (arg s₁ 4)) t₂ (.input .p) (s₁.gpr .r2).toNat := by
    have P₂ := Ip₂.value
    rw [← hr0, ← hr2] at P₂
    rw [Ip₁.value, P₂, kp]
  obtain Qe : operand (State.addr (arg s₁ 4)) t₁ (.input .q) (s₁.gpr .r3).toNat =
      operand (State.addr (arg s₁ 4)) t₂ (.input .q) (s₁.gpr .r3).toNat := by
    have Q₂ := Iq₂.value
    rw [← hr0, ← hr2, ← hr3] at Q₂
    rw [Iq₁.value, Q₂, kq]
  unfold Prevalidated.sized
  refine SameTrace.assoc_left (SameTrace.seq (check_trace F₁.ws F₂.ws hz hz wp wq Ip₁.toReady Rp₂ Iq₁.toReady Rq₂
      (pe F₁ F₂ (c := 0) (.input .p, (s₁.gpr .r2).toNat) (by simp [verifyIns]))
      (pe F₁ F₂ (c := 0) (.input .q, (s₁.gpr .r3).toNat) (by simp [verifyIns])))
    (check_ok F₁.ws hz wp wq Ip₁.toReady Iq₁.toReady rfl rfl) (check_ok F₂.ws hz wp wq Rp₂ Rq₂ rfl rfl)
    fun v₁ v₂ ⟨Z₁, K₁, D₁, S₁, O₁⟩ ⟨Z₂, K₂, D₂, S₂, O₂⟩ => ?_)
  obtain kee : ∀ r ∈ shapeRanges, r.1 + r.2 ≤ (arg s₁ 5).toNat * 8 ∧
      (r.1 + r.2 ≤ 64 ∨ 164 ≤ r.1 ∨ (112 ≤ r.1 ∧ r.1 + r.2 ≤ 128)) := fun r hr => by
    simp only [shapeRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simp only <;> omega_arith
  obtain G₁ := F₁.keep (verifyFields_ok s₁) S₁ (by decide) O₁ kee
  obtain G₂ := F₂.keep (verifyFields_ok s₂) S₂ (by decide) O₂ kee
  refine SameTrace.seq_ite (by rw [eval_eq, eval_eq, Z₁, Z₂, Pe, Qe]) (fun _ => ?_) (fun hf => ?_)
  · exact failure_trace false G₁.ws G₂.ws (by omega_arith) (by omega_arith) (fun h => nomatch h) (fun h => nomatch h)
  · have valid : shapeValid (operand (State.addr (arg s₁ 4)) t₁ (.input .p) (s₁.gpr .r2).toNat)
        (operand (State.addr (arg s₁ 4)) t₁ (.input .q) (s₁.gpr .r3).toNat) := by
      rw [eval_eq, Z₁] at hf
      exact Classical.not_not.mp (of_decide_eq_false (Option.some.inj hf))
    obtain valid₂ : shapeValid (operand (State.addr (arg s₁ 4)) t₂ (.input .p) (s₁.gpr .r2).toNat)
        (operand (State.addr (arg s₁ 4)) t₂ (.input .q) (s₁.gpr .r3).toNat) := by rw [← Pe, ← Qe]; exact valid
    obtain hm₁ : maskW (State.addr (arg s₁ 4)) v₁ = BitVec.allOnes 32 := by rw [K₁]; simp [mask32, valid]
    obtain hm₂ : maskW (State.addr (arg s₁ 4)) v₂ = BitVec.allOnes 32 := by rw [K₂]; simp [mask32, valid₂]
    obtain Vp : verifyVal s₂ 0 (.input .p) = verifyVal s₁ 0 (.input .p) := by
      simp only [verifyVal]; rw [← hr0, ← hr2, kp]
    obtain Vq : verifyVal s₂ 0 (.input .q) = verifyVal s₁ 0 (.input .q) := by
      simp only [verifyVal]; rw [← hr0, ← hr2, ← hr3, kq]
    rw [Ip₁.value, Iq₁.value] at valid
    let c := min (arg s₁ 3).toNat (qWidth (verifyVal s₁ 0 (.input .q)))
    obtain hc₁ : countValue (State.addr (arg s₁ 4)) v₁ Core.digestPrefix = c := by
      refine D₁.trans ?_
      rw [F₁.field (d := 108) (v := arg s₁ 3) (by simp), Iq₁.value]
      rfl
    obtain hc₂ : countValue (State.addr (arg s₁ 4)) v₂ Core.digestPrefix = c := by
      refine D₂.trans ?_
      rw [F₂.field (d := 108) (v := arg s₂ 3) (by simp), ← a3, ← Qe, Iq₁.value]
      rfl
    obtain C₁ := verifyCtx h₁ rfl rfl G₁ rfl rfl (Nat.min_le_left _ _ : c ≤ (arg s₁ 3).toNat)
    obtain C₂ := verifyCtx h₂ hb₂ hz₂ G₂ (by rw [hr2] : (s₂.gpr .r2).toNat = (s₁.gpr .r2).toNat)
      (by rw [hr3] : (s₂.gpr .r3).toNat = (s₁.gpr .r3).toNat)
      (by rw [← a3]; exact Nat.min_le_left _ _ : c ≤ (arg s₂ 3).toNat)
    obtain X : Pair (State.addr (arg s₁ 4)) ((arg s₁ 5).toNat * 8) ((arg s₁ 5).toNat * 8) (s₁.gpr .r2).toNat
        (s₁.gpr .r3).toNat (((s₁.gpr .r2).toNat + 7) / 8) (((s₁.gpr .r3).toNat + 7) / 8)
        (verifyIns (s₁.gpr .r2).toNat (s₁.gpr .r3).toNat c) (verifyVal s₁ c) (verifyVal s₂ c) v₁ v₂ :=
      ⟨C₁, C₂, pe G₁ G₂, Vp.symm, Vq.symm⟩
    obtain mp : (.input .p, (s₁.gpr .r2).toNat) ∈ verifyIns (s₁.gpr .r2).toNat (s₁.gpr .r3).toNat c := by
      simp [verifyIns]
    obtain mq : (.input .q, (s₁.gpr .r3).toNat) ∈ verifyIns (s₁.gpr .r2).toNat (s₁.gpr .r3).toNat c := by
      simp [verifyIns]
    obtain mg : (.input .g, (s₁.gpr .r2).toNat) ∈ verifyIns (s₁.gpr .r2).toNat (s₁.gpr .r3).toNat c := by
      simp [verifyIns]
    obtain my : (.input .y, (s₁.gpr .r2).toNat) ∈ verifyIns (s₁.gpr .r2).toNat (s₁.gpr .r3).toNat c := by
      simp [verifyIns]
    obtain mr : (.input .signature, (s₁.gpr .r3).toNat) ∈ verifyIns (s₁.gpr .r2).toNat (s₁.gpr .r3).toNat c := by
      simp [verifyIns]
    obtain ms : (.signatureS, (s₁.gpr .r3).toNat) ∈ verifyIns (s₁.gpr .r2).toNat (s₁.gpr .r3).toNat c := by
      simp [verifyIns]
    obtain md : (.input .digest, c) ∈ verifyIns (s₁.gpr .r2).toNat (s₁.gpr .r3).toNat c := by simp [verifyIns]
    obtain B₁ := shape_bounds valid
    obtain Dm₁ : DomainOk (verifyVal s₁ c (.input .p)) (verifyVal s₁ c (.input .q)) :=
      ⟨B₁.1, B₁.2.1, B₁.2.2.1, B₁.2.2.2⟩
    obtain Dm₂ : DomainOk (verifyVal s₂ c (.input .p)) (verifyVal s₂ c (.input .q)) := by
      have e₁ : verifyVal s₂ c (.input .p) = verifyVal s₁ c (.input .p) := Vp
      have e₂ : verifyVal s₂ c (.input .q) = verifyVal s₁ c (.input .q) := Vq
      rw [e₁, e₂]; exact Dm₁
    exact SameTrace.seq (prevBody_trace X mp mq mg my mr ms md hc₁ hc₂ Dm₁ Dm₂)
      (prevBody_ok X.C₁.S (X.C₁.inp mp) (X.C₁.inp mq) (X.C₁.inp mg) (X.C₁.inp my) (X.C₁.inp mr) (X.C₁.inp ms)
        (X.C₁.inp md) hc₁ Dm₁.hP Dm₁.hPo Dm₁.hQ Dm₁.hQo hm₁ pc₁)
      (prevBody_ok X.C₂.S (X.C₂.inp mp) (X.C₂.inp mq) (X.C₂.inp mg) (X.C₂.inp my) (X.C₂.inp mr) (X.C₂.inp ms)
        (X.C₂.inp md) hc₂ Dm₂.hP Dm₂.hPo Dm₂.hQ Dm₂.hQo hm₂ pc₂)
      fun w₁ w₂ ⟨_, Rn₁⟩ ⟨_, Rn₂⟩ => tail_trace (Rn₁.ws G₁.ws) (Rn₂.ws G₂.ws)

end VG.Proof.Dsa.Arm
