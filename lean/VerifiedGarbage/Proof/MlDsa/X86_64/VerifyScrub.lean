module

public import VerifiedGarbage.Proof.MlDsa.X86_64.FnScrub
public import VerifiedGarbage.Proof.MlDsa.X86_64.KeyGen.Inst
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Impl.MlDsa.X86_64.KeyGen.Inst
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Backend
public import VerifiedGarbage.Proof.MlDsa.X86_64.KeyGen.Call
public import VerifiedGarbage.TCB.X86_64.Target
import VerifiedGarbage.Proof.MlKem.X86_64.YLanes
import VerifiedGarbage.Proof.MlDsa.X86_64.Lea
public import VerifiedGarbage.Proof.MlDsa.DecideAt
public import VerifiedGarbage.Proof.MlDsa.KeyGen.Leak
public import VerifiedGarbage.Proof.MlDsa.X86_64.KeyGen.Mask
public import VerifiedGarbage.Proof.MlDsa.X86_64.KeyGen.RestRow
public import VerifiedGarbage.Proof.MlDsa.X86_64.KeyGen.Samp8
public import VerifiedGarbage.Proof.MlDsa.X86_64.PkTr
import VerifiedGarbage.Proof.MlKem.X86_64.Lit
public import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.Prims
public import VerifiedGarbage.Proof.MlDsa.X86_64.PreparedKey.Prepare
public import VerifiedGarbage.Proof.MlDsa.X86_64.PreparedKey.Scrub
import VerifiedGarbage.Proof.Framework.X86_64.Lit
public import VerifiedGarbage.Proof.MlDsa.X86_64.PreparedKey.ExternalMu
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.Verified
public import VerifiedGarbage.Impl.MlDsa.X86_64.Sign.Sign
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.Inst
public import VerifiedGarbage.Spec.MlDsa.Contract
public import VerifiedGarbage.Proof.MlDsa.X86_64.Message.SignFn
public import VerifiedGarbage.Proof.MlDsa.PreparedKeyContract
public import VerifiedGarbage.Proof.MlDsa.Pack.Arith
public import VerifiedGarbage.Proof.MlDsa.Pack.Stream
public import VerifiedGarbage.Proof.MlDsa.Sign.Bounds
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.PhaseCCT
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.PhaseDCT
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.PhaseKCT
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.PhaseOCT
public import VerifiedGarbage.Proof.MlKem.X86_64.CompressEncode
public import VerifiedGarbage.Proof.MlKem.X86_64.DecodeDecompress
public import VerifiedGarbage.Impl.MlDsa.X86_64.Message
public import VerifiedGarbage.Proof.MlDsa.X86_64.Message.SignVerified
public import VerifiedGarbage.Proof.MlDsa.X86_64.Message.SignCT
public import VerifiedGarbage.Proof.MlDsa.X86_64.Message.SignCorrect
public import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.Instrs
public import VerifiedGarbage.Proof.MlDsa.Verify.Bounds
public import VerifiedGarbage.Proof.MlDsa.Verify.Mem
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Same
public import VerifiedGarbage.Proof.MlDsa.X86_64.Pack.HintPack
public import VerifiedGarbage.Proof.MlDsa.X86_64.Pack.HintUnpack
public import VerifiedGarbage.Proof.MlDsa.X86_64.Pack.SimpleBitPack
public import VerifiedGarbage.Proof.MlDsa.X86_64.Pack.Unpack
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.BallCT
public import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.CTCompute
public import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.CTStages
public import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.Control
public import VerifiedGarbage.Proof.MlDsa.X86_64.Message.VerifyVerified
public import VerifiedGarbage.Spec.MlDsa.CachedVerify
public import VerifiedGarbage.Proof.Framework.X86_64.Frame
public import VerifiedGarbage.Proof.Framework.X86_64.Scrub
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubOr
public import VerifiedGarbage.Proof.MlDsa.X86_64.Scrub
public import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.CallPack
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubSavedFns

/-!
# ML-DSA's verification on x86-64, without secret residue

Each function as emitted (`Impl.MlDsa.X86_64.Fn`), over any implementation of
the polynomial arithmetic (`ArithImpl`), with its whole stack wiped by its
cleanup at the implementation's level: its code over the stub, but for the
call of the verification over the implementation, which is that over the stub with
the implementation's functions (`FnScrub`). Each variant stores the addresses
of its functions and calls code that every variant shares
(`verifiedScrubbedSlotted`, `verifiedScrubbedSlottedR`).
-/

-- separate module: the kernel's evaluation of the cleanup's side conditions, which a registration file may not hold

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.VerifyScrub

open VG.X86_64 VG.X86_64.Scrub VG.Impl.Scrub.X86_64
open VG.Proof.MlDsa.X86_64 (ArithImpl)
open VG.Proof.MlDsa.X86_64.FnScrub (stub stubStack vstub vlevel)
open VG.Proof.Sha3.X86_64.Scrub (Variant)
open VG.Proof.MlDsa.X86_64.Verify (primsWith prims_okWith verify_spSafe)
open VG.Proof.MlDsa.X86_64.Message (verifyFn verifyMessage_verified verifyMessage_spSafe
  verifyMessagePrepared_verified verifyPrepared_sat)

section
open VG.Impl.MlDsa.X86_64.Verify (Prims Caller viaR slots slotNames)
open VG.Impl.MlDsa.X86_64.Fn (verifyShared)

/-! ## The calls through slots -/

theorem slotted_seqR {sl : List (Nat × String)} {off : Nat} {f g : Nat → Prog isa} (h : ∀ i, Slotted sl off (f i) (g i)) :
    ∀ n a, Slotted sl off (Impl.MlDsa.X86_64.Verify.seqR f a n) (Impl.MlDsa.X86_64.Verify.seqR g a n)
  | 0, _ => .refl _
  | n + 1, a => .seq (h a) (slotted_seqR h n (a + 1))

theorem body_slotted (P : Prims) (p : Spec.MlDsa.Params) {off j : Nat} (ho : off + 8 * (j + 1) = 104) :
    Slotted (slotOffs j (slotNames P p)) off (Impl.MlDsa.X86_64.Verify.verify P p viaR) (verifyShared P p) := by
  have h : ∀ k n c, (8 * (j + 1 + k), n) ∈ slotOffs j (slotNames P p) →
      Slotted (slotOffs j (slotNames P p)) off (viaR k n c) (slots 104 k n c) := fun k n c hm => by
    have := Slotted.slotR (off := off) c hm
    rwa [show off + 8 * (j + 1 + k) = 104 + 8 * k by omega] at this
  have h₀ : ∀ c, Slotted (slotOffs j (slotNames P p)) off (viaR 0 _ c) (slots 104 0 _ c) := fun c => h 0 _ c (.head _)
  have h₁ : ∀ c, Slotted (slotOffs j (slotNames P p)) off (viaR 1 _ c) (slots 104 1 _ c) := fun c => h 1 _ c (.tail _ (.head _))
  have h₂ : ∀ c, Slotted (slotOffs j (slotNames P p)) off (viaR 2 _ c) (slots 104 2 _ c) := fun c => h 2 _ c (.tail _ (.tail _ (.head _)))
  have h₃ : ∀ c, Slotted (slotOffs j (slotNames P p)) off (viaR 3 _ c) (slots 104 3 _ c) := fun c =>
    h 3 _ c (.tail _ (.tail _ (.tail _ (.head _))))
  have h₄ : ∀ c, Slotted (slotOffs j (slotNames P p)) off (viaR 4 _ c) (slots 104 4 _ c) := fun c =>
    h 4 _ c (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have h₅ : ∀ c, Slotted (slotOffs j (slotNames P p)) off (viaR 5 _ c) (slots 104 5 _ c) := fun c =>
    h 5 _ c (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  have h₆ : ∀ c, Slotted (slotOffs j (slotNames P p)) off (viaR 6 _ c) (slots 104 6 _ c) := fun c =>
    h 6 _ c (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  have h₇ : ∀ c, Slotted (slotOffs j (slotNames P p)) off (viaR 7 _ c) (slots 104 7 _ c) := fun c =>
    h 7 _ c (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
  have h₈ : ∀ c, Slotted (slotOffs j (slotNames P p)) off (viaR 8 _ c) (slots 104 8 _ c) := fun c =>
    h 8 _ c (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
  have h₉ : ∀ c, Slotted (slotOffs j (slotNames P p)) off (viaR 9 _ c) (slots 104 9 _ c) := fun c =>
    h 9 _ c (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
  have h₁₀ : ∀ c, Slotted (slotOffs j (slotNames P p)) off (viaR 10 _ c) (slots 104 10 _ c) := fun c =>
    h 10 _ c (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
  have h₁₁ : ∀ c, Slotted (slotOffs j (slotNames P p)) off (viaR 11 _ c) (slots 104 11 _ c) := fun c =>
    h 11 _ c (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
  have oct : ∀ e, Slotted (slotOffs j (slotNames P p)) off (Impl.MlDsa.X86_64.Verify.aOct P p e viaR)
      (Impl.MlDsa.X86_64.Verify.aOct P p e (slots 104)) := fun e =>
    .seq (.refl _) (.seq (.seq (.refl _) (h₆ _)) (.refl _))
  have dot : ∀ r, Slotted (slotOffs j (slotNames P p)) off (Impl.MlDsa.X86_64.Verify.dot P p r viaR)
      (Impl.MlDsa.X86_64.Verify.dot P p r (slots 104)) := fun r =>
    .seq (.refl _) (h₂ _)
  have key : ∀ r, Slotted (slotOffs j (slotNames P p)) off (Impl.MlDsa.X86_64.Verify.keyRow P p r viaR)
      (Impl.MlDsa.X86_64.Verify.keyRow P p r (slots 104)) := fun r =>
    .seq (.refl _) (.ite _ (.refl _) (.seq (.seq (.refl _) (h₈ _)) (.seq (.refl _) (h₀ _))))
  have row : ∀ r, Slotted (slotOffs j (slotNames P p)) off (Impl.MlDsa.X86_64.Verify.row P p r viaR)
      (Impl.MlDsa.X86_64.Verify.row P p r (slots 104)) := fun r =>
    .seq (key r) (.seq (dot r) (.seq (.seq (.refl _) (h₁ _)) (.seq (.refl _) (h₄ _))))
  have z : ∀ i, Slotted (slotOffs j (slotNames P p)) off (Impl.MlDsa.X86_64.Verify.zOne P p i viaR)
      (Impl.MlDsa.X86_64.Verify.zOne P p i (slots 104)) := fun i =>
    .seq (.seq (.refl _) (h₇ _)) (.seq (.seq (.refl _) (h₅ _)) (.refl _))
  have samples : Slotted (slotOffs j (slotNames P p)) off (Impl.MlDsa.X86_64.Verify.samples P p viaR)
      (Impl.MlDsa.X86_64.Verify.samples P p (slots 104)) :=
    .seq (.refl _) (.seq (slotted_seqR (fun g => oct _) _ _) (.seq (slotted_seqR (fun _ => oct _) _ _) (.refl _)))
  have compute : Slotted (slotOffs j (slotNames P p)) off (Impl.MlDsa.X86_64.Verify.compute P p viaR)
      (Impl.MlDsa.X86_64.Verify.compute P p (slots 104)) :=
    .seq (slotted_seqR (fun i => .seq (.refl _) (h₀ _)) _ _) (.seq (.seq (.refl _) (h₀ _))
      (.seq (.seq (.refl _) (.seq (.refl _) (h₃ _))) (.seq (slotted_seqR row _ _) (.seq (.seq (.refl _) (.seq (.seq (.refl _) (h₉ _))
        (.seq (.seq (.refl _) (h₉ _)) (.seq (.seq (.refl _) (h₁₀ _)) (.seq (.refl _) (h₁₁ _)))))) (.refl _)))))
  exact .seq (.refl _) (.seq (.seq (.refl _) (.seq (.refl _) (.ite _ (.seq (slotted_seqR z _ _)
    (.seq (.refl _) (.ite _ (.seq samples compute) (.refl _)))) (.refl _)))) (.refl _))

theorem entry_slotted (P : Prims) (p : Spec.MlDsa.Params) (n : String) (flag : Nat) :
    Slotted (slotOffs 11 (slotNames P p)) 0
      (Impl.MlDsa.X86_64.Verify.entry n (Impl.MlDsa.X86_64.Verify.verify P p viaR) flag)
      (Impl.MlDsa.X86_64.Verify.entry n (verifyShared P p) flag) :=
  .seq (.refl _) (.call _ _ (body_slotted P p (by decide)))

theorem message_slotted (P : Prims) (p : Spec.MlDsa.Params) (n : String) (flag : Nat) :
    Slotted (slotOffs 2 (slotNames P p)) 0
      (Impl.MlDsa.X86_64.Message.verifyMessageCached n (Impl.MlDsa.X86_64.Verify.verify P p viaR) p flag)
      (Impl.MlDsa.X86_64.Message.verifyMessageCached n (verifyShared P p) p flag) :=
  .seq (.refl _) (.ite _ (.seq (.refl _) (.frame _ _ (.seq (.refl _) (.seq (.refl _)
    (.seq (.refl _) (.call _ _ (body_slotted P p (by decide)))))))) (.refl _))

/-! ## The bodies, calling each function with its address in `r11` -/

/-- Verification calling each function with its address in `r11` (`viaR`) is
verification over `P.lea`. -/
theorem verify_viaR (P : Prims) {p : Spec.MlDsa.Params} (hp : p ∈ Verify.params) :
    Impl.MlDsa.X86_64.Verify.verify P p viaR = Impl.MlDsa.X86_64.Verify.verify P.lea p := by
  simp only [Verify.params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> rfl

theorem verifyR_spSafe (v : ArithImpl) (V : Variant) {p : Spec.MlDsa.Params} (hp : p ∈ Verify.params) :
    (Impl.MlDsa.X86_64.Verify.verify (primsWith v.code V.callee) p viaR).all (fun i => !isa.writesSp i) = true := by
  rw [verify_viaR _ hp]
  exact verify_spSafe (Lea.verifyPrimsOk (prims_okWith v V.toPermutation)) hp

theorem verifyR_entry (v : ArithImpl) (V : Variant) {p : Spec.MlDsa.Params} (hp : p ∈ Verify.params) (n : String) :
    Verified X86_64.target (Impl.MlDsa.X86_64.Verify.entry n (Impl.MlDsa.X86_64.Verify.verify (primsWith v.code V.callee) p viaR) 0)
      (Spec.MlDsa.verifyContract p X86_64.abi 40) := by
  rw [verify_viaR _ hp]
  exact Message.verifyEntry_verifiedOf (Lea.verifyPrimsOk (prims_okWith v V.toPermutation)) hp n

theorem verifyR_preparedEntry (v : ArithImpl) (V : Variant) {p : Spec.MlDsa.Params} (hp : p ∈ Verify.params)
    (n : String) :
    Verified X86_64.target (Impl.MlDsa.X86_64.Verify.entry n (Impl.MlDsa.X86_64.Verify.verify (primsWith v.code V.callee) p viaR) 1)
      (Spec.MlDsa.preparedVerifyContract p X86_64.abi 40) := by
  rw [verify_viaR _ hp]
  exact Message.verifyPreparedEntry_verifiedOf (Lea.verifyPrimsOk (prims_okWith v V.toPermutation)) hp n

theorem verifyR_message (v : ArithImpl) (V : Variant) {p : Spec.MlDsa.Params} {n : String} (hp : p ∈ Message.params) :
    Verified X86_64.target (Impl.MlDsa.X86_64.Message.verifyMessageCached n
      (Impl.MlDsa.X86_64.Verify.verify (primsWith v.code V.callee) p viaR) p 0)
      (Spec.MlDsa.verifyMessageCachedContract p X86_64.abi 240) := by
  rw [verify_viaR _ hp]
  exact verifyMessage_verified (Message.verifyFnOf (Lea.verifyPrimsOk (prims_okWith v V.toPermutation)) hp) hp

theorem verifyR_messagePrepared (v : ArithImpl) (V : Variant) {p : Spec.MlDsa.Params} {n : String}
    (hp : p ∈ Message.params) (hsat : ∃ s, (Spec.MlDsa.preparedVerifyMessageContract p X86_64.abi 240).pre s) :
    Verified X86_64.target (Impl.MlDsa.X86_64.Message.verifyMessageCached n
      (Impl.MlDsa.X86_64.Verify.verify (primsWith v.code V.callee) p viaR) p 1)
      (Spec.MlDsa.preparedVerifyMessageContract p X86_64.abi 240) := by
  rw [verify_viaR _ hp]
  exact verifyMessagePrepared_verified (Message.verifyFnOf (Lea.verifyPrimsOk (prims_okWith v V.toPermutation)) hp) hp hsat

/-! ## The functions as emitted -/

variable (v : ArithImpl) (V : Variant) {p : Spec.MlDsa.Params} (e n : String)

theorem bytes_of {m₁ m₂ : Mem} {q : Addr} {N k : Nat} (hk : k ≤ N)
    (h : ∀ a, Region.Contains ⟨q, N⟩ a 1 → m₁ a = m₂ a) : Spec.Sha3.bytesAt m₂ q k = Spec.Sha3.bytesAt m₁ q k :=
  Proof.MlDsa.X86_64.Scrub.bytesAt_of hk h

theorem pk_le : p.pkLen ≤ Spec.MlDsa.preparedPublicKeyBytes p := by
  unfold Spec.MlDsa.preparedPublicKeyBytes; omega

/-- `verifyContract`'s postcondition, of the bytes it reads. -/
def Vmu (p : Spec.MlDsa.Params) (pk mu sig : List Byte) (r : BitVec 32) : Prop :=
  let v := fun b => Spec.MlDsa.verifyMu p b pk mu sig
  (r = 1 ∧ ∃ b, v b = some true) ∨ (r = 0 ∧ v Spec.MlDsa.minBounds ≠ some true)

/-- `verifyMessageCachedContract`'s postcondition, of the bytes it reads. -/
def Vmsg (p : Spec.MlDsa.Params) (pk msg ctx sig : List Byte) (r : BitVec 32) : Prop :=
  match Spec.MlDsa.formatMessage ctx msg with
  | none => r = 2
  | some M' =>
    let v := fun b => Spec.MlDsa.verifyInternal p b pk M' sig
    (r = 1 ∧ ∃ b, v b = some true) ∨ (r = 0 ∧ v Spec.MlDsa.minBounds ≠ some true)

theorem verify_sat8 {p : Spec.MlDsa.Params} (hp : p ∈ Verify.params) (fs : List String) :
    ∃ s, (Spec.MlDsa.verifyContract p (X86_64.abi.withFns fs) 240).pre s := by
  have h0 : ∃ s, (Spec.MlDsa.verifyContract p X86_64.abi 240).pre s := by
    simp only [Verify.params, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · sig_implies_sat [Spec.MlDsa.verifyContract, Spec.MlDsa.verifySig, X86_64.abi, VG.X86_64.argRegs]
        [Verify.verifySat] using Verify.verifySat Spec.MlDsa.mlDsa44
    · sig_implies_sat [Spec.MlDsa.verifyContract, Spec.MlDsa.verifySig, X86_64.abi, VG.X86_64.argRegs]
        [Verify.verifySat] using Verify.verifySat Spec.MlDsa.mlDsa65
    · sig_implies_sat [Spec.MlDsa.verifyContract, Spec.MlDsa.verifySig, X86_64.abi, VG.X86_64.argRegs]
        [Verify.verifySat] using Verify.verifySat Spec.MlDsa.mlDsa87
  obtain ⟨s, h⟩ := h0
  exact ⟨s, by cases fs <;> exact h⟩

open VG.Spec.MlDsa in
theorem preparedVerify_sat8 {P : Impl.MlDsa.X86_64.Verify.Prims} (C : Verify.PrimsOk P) {p : Params}
    (hp : p ∈ Verify.params) (fs : List String) :
    ∃ s, (preparedVerifyContract p (X86_64.abi.withFns fs) 240).pre s := by
  have h0 : ∃ s, (preparedVerifyContract p X86_64.abi 240).pre s := by
    have hsz : p.pkLen < 0x10000 ∧ preparedPublicKeyBytes p < 0x7000 := by
      simp only [Verify.params, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> decide
    obtain ⟨_, s', _, _, _, hk⟩ := Verify.Prepare.preparePublic_correct C hp _
      (Proof.MlDsa.X86_64.Message.runSat_pre hsz.1 (by omega_using [hsz]))
    refine ⟨Verify.Prepared.externalSat p s'.mem, ?_⟩
    simp only [Verify.params, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;>
      sig_pre [preparedVerifyContract, preparedVerifySig, X86_64.abi, X86_64.argRegs] <;> sig_and_intros
    all_goals first | exact hk | rfl | decide | exact Region.disjoint_of_sep (by decide)
  obtain ⟨s, h⟩ := h0
  exact ⟨s, by cases fs <;> exact h⟩

/-- `Fn.verifyEntry` over `v`, with the flag 0, meets its contract in constant time and returns without
secret residue. -/
theorem verifyEntry_scrubbed (hp : p ∈ Verify.params)
    (hs : calleeSide (Impl.MlDsa.X86_64.Verify.entry n (Impl.MlDsa.X86_64.Verify.verify (primsWith v.code V.callee) p viaR) 0)
      (vlevel v V).level 40 = true) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.verifyEntry e n (vlevel v V) (primsWith v.code V.callee) p 0)
      (Spec.MlDsa.verifyContract p (X86_64.abi.withFns (slotNames (primsWith v.code V.callee) p)) 240) 32 := by
  refine verifiedScrubbedSlottedRS (sig := Spec.MlDsa.verifySig p) (stack := 40) (bytes := 184) (j := 11) (vlevel v V)
    (verifyR_entry v V hp n) (entry_slotted _ p n 0)
    (Proof.MlDsa.X86_64.Message.verifyEntry_spSafe (verifyR_spSafe v V hp) 0)
    hs (by show 4 ≤ 6; decide) rfl (by simp only [List.length_cons, List.length_nil]; decide)
    (by decide) (fun vs m₁ m₂ hl hb h => ?_) (fun vs m₁ m₂ m' r hl hp hb h => ?_)
    (fun vs m m₁ m₂ r hl hp hb h => ?_) (Verify.verify_sat p hp) (verify_sat8 hp _) (fun f hf vs m₁ m₂ hl hp hb _ => ?_) (by decide)
  · match vs, hl with
    | [pk, mu, sig, sc], _ =>
      exact h
  · match vs, hl with
    | [pk, mu, sig, sc], _ =>
      simp only [Spec.MlDsa.verifySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have h' : Vmu p (Spec.Sha3.bytesAt m₁ pk p.pkLen) (Spec.Sha3.bytesAt m₁ mu 64)
        (Spec.Sha3.bytesAt m₁ sig p.sigLen) r := h
      show Vmu p (Spec.Sha3.bytesAt m₂ pk p.pkLen) (Spec.Sha3.bytesAt m₂ mu 64)
        (Spec.Sha3.bytesAt m₂ sig p.sigLen) r
      rw [bytes_of (Nat.le_refl _) hb.1, bytes_of (Nat.le_refl _) hb.2.1, bytes_of (Nat.le_refl _) hb.2.2.1]
      exact h'
  · match vs, hl with
    | [pk, mu, sig, sc], _ => exact h
  · obtain rfl := Option.some.inj hf
    match vs, hl with
    | [pk, mu, sig, sc], _ =>
      simp only [Spec.MlDsa.verifySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Spec.MlDsa.leakBytes (Spec.Sha3.bytesAt m₁ pk p.pkLen ++ Spec.Sha3.bytesAt m₁ mu 64 ++
          Spec.Sha3.bytesAt m₁ sig p.sigLen) =
        Spec.MlDsa.leakBytes (Spec.Sha3.bytesAt m₂ pk p.pkLen ++ Spec.Sha3.bytesAt m₂ mu 64 ++
          Spec.Sha3.bytesAt m₂ sig p.sigLen)
      rw [bytes_of (Nat.le_refl _) hb.1, bytes_of (Nat.le_refl _) hb.2.1, bytes_of (Nat.le_refl _) hb.2.2.1]

/-- `Fn.verifyEntry` over `v`, with the flag 1, meets its contract in constant time and returns without
secret residue. -/
theorem preparedVerifyEntry_scrubbed (hp : p ∈ Verify.params)
    (hs : calleeSide (Impl.MlDsa.X86_64.Verify.entry n (Impl.MlDsa.X86_64.Verify.verify (primsWith v.code V.callee) p viaR) 1)
      (vlevel v V).level 40 = true) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.verifyEntry e n (vlevel v V) (primsWith v.code V.callee) p 1)
      (Spec.MlDsa.preparedVerifyContract p (X86_64.abi.withFns (slotNames (primsWith v.code V.callee) p)) 240) 32 := by
  refine verifiedScrubbedSlottedRS (sig := Spec.MlDsa.preparedVerifySig p) (stack := 40) (bytes := 184) (j := 11) (vlevel v V)
    (verifyR_preparedEntry v V hp n) (entry_slotted _ p n 1)
    (Proof.MlDsa.X86_64.Message.verifyEntry_spSafe (verifyR_spSafe v V hp) 1)
    hs (by show 4 ≤ 6; decide) rfl (by simp only [List.length_cons, List.length_nil]; decide)
    (by decide) (fun vs m₁ m₂ hl hb h => ?_) (fun vs m₁ m₂ m' r hl hp hb h => ?_)
    (fun vs m m₁ m₂ r hl hp hb h => ?_) (Verify.Prepared.sat (prims_okWith v V.toPermutation) hp)
    (preparedVerify_sat8 (prims_okWith v V.toPermutation) hp _) (fun f hf vs m₁ m₂ hl hp hb _ => ?_) (by decide)
  · match vs, hl with
    | [pk, mu, sig, sc], _ =>
      simp only [Spec.MlDsa.preparedVerifySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      exact Message.preparedPk_congr (bytes_of (Nat.le_refl _) hb.1) h
  · match vs, hl with
    | [pk, mu, sig, sc], _ =>
      simp only [Spec.MlDsa.preparedVerifySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have h' : Vmu p (Spec.Sha3.bytesAt m₁ pk p.pkLen) (Spec.Sha3.bytesAt m₁ mu 64)
        (Spec.Sha3.bytesAt m₁ sig p.sigLen) r := h
      show Vmu p (Spec.Sha3.bytesAt m₂ pk p.pkLen) (Spec.Sha3.bytesAt m₂ mu 64)
        (Spec.Sha3.bytesAt m₂ sig p.sigLen) r
      rw [bytes_of pk_le hb.1, bytes_of (Nat.le_refl _) hb.2.1, bytes_of (Nat.le_refl _) hb.2.2.1]
      exact h'
  · match vs, hl with
    | [pk, mu, sig, sc], _ => exact h
  · obtain rfl := Option.some.inj hf
    match vs, hl with
    | [pk, mu, sig, sc], _ =>
      simp only [Spec.MlDsa.preparedVerifySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Spec.MlDsa.leakBytes (Spec.Sha3.bytesAt m₁ pk p.pkLen ++ Spec.Sha3.bytesAt m₁ mu 64 ++
          Spec.Sha3.bytesAt m₁ sig p.sigLen) =
        Spec.MlDsa.leakBytes (Spec.Sha3.bytesAt m₂ pk p.pkLen ++ Spec.Sha3.bytesAt m₂ mu 64 ++
          Spec.Sha3.bytesAt m₂ sig p.sigLen)
      rw [bytes_of pk_le hb.1, bytes_of (Nat.le_refl _) hb.2.1, bytes_of (Nat.le_refl _) hb.2.2.1]

/-- `Fn.verifyMessage` over `v`, with the flag 0, meets its contract in constant time and returns without
secret residue. -/
theorem verifyMessage_scrubbed (hp : p ∈ Message.params)
    (hs : calleeSide (Impl.MlDsa.X86_64.Message.verifyMessageCached n
      (Impl.MlDsa.X86_64.Verify.verify (primsWith v.code V.callee) p viaR) p 0) (vlevel v V).level 240 = true) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.verifyMessage e n (vlevel v V) (primsWith v.code V.callee) p 0)
      (Spec.MlDsa.verifyMessageCachedContract p (X86_64.abi.withFns (slotNames (primsWith v.code V.callee) p)) 400) 32 := by
  refine verifiedScrubbedSlottedA (sig := Spec.MlDsa.verifyMessageCachedSig p) (stack := 240) (bytes := 120) (b := 24) (vlevel v V)
    (verifyR_message v V hp) (message_slotted _ p n 0)
    (verifyMessage_spSafe (verifyR_spSafe v V hp) 0)
    hs (by show 6 ≤ 8; decide) (by show 0 < 2; decide) (by simp only [List.length_cons, List.length_nil]; show 8 * (2 + 12) ≤ 120 ∧ _; decide)
    (by show 8 * 2 + 8 ≤ 24 ∧ _; decide) (by decide) (fun vs m₁ m₂ hl hb _ h => ?_) (fun vs m₁ m₂ m' r hl _ hb _ h => ?_)
    (fun vs m m₁ m₂ r hl hp hb h => ?_) (Message.verifyMessage_satA hp) (fun vs m₁ m₂ hl _ hb _ => ?_)
  · match vs, hl with
    | [pk, msg, msgLen, ctx, ctxLen, sig, sc, tr], _ =>
      simp only [Spec.MlDsa.verifyMessageCachedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Spec.Sha3.bytesAt m₂ tr 64 = Spec.MlDsa.pkTr (Spec.Sha3.bytesAt m₂ pk p.pkLen)
      rw [bytes_of (Nat.le_refl _) hb.2.2.2.2.2, bytes_of (Nat.le_refl _) hb.1]
      exact h
  · match vs, hl with
    | [pk, msg, msgLen, ctx, ctxLen, sig, sc, tr], _ =>
      simp only [Spec.MlDsa.verifyMessageCachedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have h' : Vmsg p (Spec.Sha3.bytesAt m₁ pk p.pkLen) (Spec.Sha3.bytesAt m₁ msg msgLen.toNat)
        (Spec.Sha3.bytesAt m₁ ctx ctxLen.toNat) (Spec.Sha3.bytesAt m₁ sig p.sigLen) r := h
      show Vmsg p (Spec.Sha3.bytesAt m₂ pk p.pkLen) (Spec.Sha3.bytesAt m₂ msg msgLen.toNat)
        (Spec.Sha3.bytesAt m₂ ctx ctxLen.toNat) (Spec.Sha3.bytesAt m₂ sig p.sigLen) r
      rw [bytes_of (Nat.le_refl _) hb.1, bytes_of (Nat.le_refl _) hb.2.1, bytes_of (Nat.le_refl _) hb.2.2.1, bytes_of (Nat.le_refl _) hb.2.2.2.1]
      exact h'
  · match vs, hl with
    | [pk, msg, msgLen, ctx, ctxLen, sig, sc, tr], _ => exact h
  · match vs, hl with
    | [pk, msg, msgLen, ctx, ctxLen, sig, sc, tr], _ =>
      simp only [Spec.MlDsa.verifyMessageCachedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Spec.MlDsa.leakBytes (Spec.Sha3.bytesAt m₁ pk p.pkLen ++ Spec.Sha3.bytesAt m₁ msg msgLen.toNat ++
          Spec.Sha3.bytesAt m₁ ctx ctxLen.toNat ++ Spec.Sha3.bytesAt m₁ sig p.sigLen) =
        Spec.MlDsa.leakBytes (Spec.Sha3.bytesAt m₂ pk p.pkLen ++ Spec.Sha3.bytesAt m₂ msg msgLen.toNat ++
          Spec.Sha3.bytesAt m₂ ctx ctxLen.toNat ++ Spec.Sha3.bytesAt m₂ sig p.sigLen)
      rw [bytes_of (Nat.le_refl _) hb.1, bytes_of (Nat.le_refl _) hb.2.1, bytes_of (Nat.le_refl _) hb.2.2.1, bytes_of (Nat.le_refl _) hb.2.2.2.1]

/-- `Fn.verifyMessage` over `v`, with the flag 1, meets its contract in constant time and returns without
secret residue. -/
theorem preparedVerifyMessage_scrubbed (hp : p ∈ Message.params)
    (hs : calleeSide (Impl.MlDsa.X86_64.Message.verifyMessageCached n
      (Impl.MlDsa.X86_64.Verify.verify (primsWith v.code V.callee) p viaR) p 1) (vlevel v V).level 240 = true) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.verifyMessage e n (vlevel v V) (primsWith v.code V.callee) p 1)
      (Spec.MlDsa.preparedVerifyMessageContract p (X86_64.abi.withFns (slotNames (primsWith v.code V.callee) p)) 400) 32 := by
  refine verifiedScrubbedSlottedA (sig := Spec.MlDsa.preparedVerifyMessageSig p) (stack := 240) (bytes := 120) (b := 24) (vlevel v V)
    (verifyR_messagePrepared v V hp ((verifyPrepared_sat (prims_okWith v V.toPermutation) hp).imp fun _ =>
      Sig.contract_pre_stack (sig := Spec.MlDsa.preparedVerifyMessageSig p) (by show 6 ≤ 8; decide) (by decide))) (message_slotted _ p n 1)
    (verifyMessage_spSafe (verifyR_spSafe v V hp) 1)
    hs (by show 6 ≤ 8; decide) (by show 0 < 2; decide) (by simp only [List.length_cons, List.length_nil]; show 8 * (2 + 12) ≤ 120 ∧ _; decide)
    (by show 8 * 2 + 8 ≤ 24 ∧ _; decide) (by decide) (fun vs m₁ m₂ hl hb _ h => ?_) (fun vs m₁ m₂ m' r hl _ hb _ h => ?_)
    (fun vs m m₁ m₂ r hl hp hb h => ?_) (Message.verifyPrepared_satA (prims_okWith v V.toPermutation) hp) (fun vs m₁ m₂ hl _ hb _ => ?_)
  · match vs, hl with
    | [pk, msg, msgLen, ctx, ctxLen, sig, sc, tr], _ =>
      simp only [Spec.MlDsa.preparedVerifyMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      obtain ⟨h₁, h₂⟩ := h
      refine ⟨Message.preparedPk_congr (bytes_of (Nat.le_refl _) hb.1) h₁, ?_⟩
      show Spec.Sha3.bytesAt m₂ tr 64 = Spec.MlDsa.pkTr (Spec.Sha3.bytesAt m₂ pk p.pkLen)
      rw [bytes_of (Nat.le_refl _) hb.2.2.2.2.2, bytes_of pk_le hb.1]
      exact h₂
  · match vs, hl with
    | [pk, msg, msgLen, ctx, ctxLen, sig, sc, tr], _ =>
      simp only [Spec.MlDsa.preparedVerifyMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have h' : Vmsg p (Spec.Sha3.bytesAt m₁ pk p.pkLen) (Spec.Sha3.bytesAt m₁ msg msgLen.toNat)
        (Spec.Sha3.bytesAt m₁ ctx ctxLen.toNat) (Spec.Sha3.bytesAt m₁ sig p.sigLen) r := h
      show Vmsg p (Spec.Sha3.bytesAt m₂ pk p.pkLen) (Spec.Sha3.bytesAt m₂ msg msgLen.toNat)
        (Spec.Sha3.bytesAt m₂ ctx ctxLen.toNat) (Spec.Sha3.bytesAt m₂ sig p.sigLen) r
      rw [bytes_of pk_le hb.1, bytes_of (Nat.le_refl _) hb.2.1, bytes_of (Nat.le_refl _) hb.2.2.1, bytes_of (Nat.le_refl _) hb.2.2.2.1]
      exact h'
  · match vs, hl with
    | [pk, msg, msgLen, ctx, ctxLen, sig, sc, tr], _ => exact h
  · match vs, hl with
    | [pk, msg, msgLen, ctx, ctxLen, sig, sc, tr], _ =>
      simp only [Spec.MlDsa.preparedVerifyMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Spec.MlDsa.leakBytes (Spec.Sha3.bytesAt m₁ pk p.pkLen ++ Spec.Sha3.bytesAt m₁ msg msgLen.toNat ++
          Spec.Sha3.bytesAt m₁ ctx ctxLen.toNat ++ Spec.Sha3.bytesAt m₁ sig p.sigLen) =
        Spec.MlDsa.leakBytes (Spec.Sha3.bytesAt m₂ pk p.pkLen ++ Spec.Sha3.bytesAt m₂ msg msgLen.toNat ++
          Spec.Sha3.bytesAt m₂ ctx ctxLen.toNat ++ Spec.Sha3.bytesAt m₂ sig p.sigLen)
      rw [bytes_of pk_le hb.1, bytes_of (Nat.le_refl _) hb.2.1, bytes_of (Nat.le_refl _) hb.2.2.1, bytes_of (Nat.le_refl _) hb.2.2.2.1]

theorem entry_spSafe (hp : p ∈ Verify.params) (flag : Nat) :
    (Impl.MlDsa.X86_64.Fn.verifyEntry e n (vlevel v V) (primsWith v.code V.callee) p flag).all (fun i => !isa.writesSp i) = true :=
  VG.X86_64.withSave_spSafe [.rbp] (scrubKs_spSafe (forwardAt_spSafe ((entry_slotted _ p n flag).all (fun _ => rfl)
    (Proof.MlDsa.X86_64.Message.verifyEntry_spSafe (verifyR_spSafe v V hp) flag))))

theorem message_spSafe (hp : p ∈ Verify.params) (flag : Nat) :
    (Impl.MlDsa.X86_64.Fn.verifyMessage e n (vlevel v V) (primsWith v.code V.callee) p flag).all (fun i => !isa.writesSp i) = true :=
  withSaveArgs_spSafe (scrubKs_spSafe (forwardS_spSafe ((message_slotted _ p n flag).all (fun _ => rfl)
    (verifyMessage_spSafe (verifyR_spSafe v V hp) flag))))

end

theorem verify44_stub : stubCalleeG (Impl.MlDsa.X86_64.Verify.entry "s" (Impl.MlDsa.X86_64.Verify.verify vstub Spec.MlDsa.mlDsa44) 0) VecLevel.sse.level stubStack 40 = true := by decide +kernel

/-- `Spec.MlDsa.verify44Api`'s function as emitted over `v` meets its contract in constant time
and returns without secret residue. -/
theorem verify44_scrubbed (v : ArithImpl) (V : Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.verifyEntry "vg_mldsa44_verify_shared" "vg_mldsa44_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa44 0)
      (Spec.MlDsa.verify44Api.contract (X86_64.abi.withFns (Impl.MlDsa.X86_64.Verify.slotNames (primsWith v.code V.callee) Spec.MlDsa.mlDsa44)) 240) 32 :=
  verifyEntry_scrubbed v V _ _ (List.mem_cons_self ..)
    (calleeSide_of_fillG (by have hb := FnScrub.verifyBody44_fill v V; unfold Impl.MlDsa.X86_64.Verify.entry; fill_gen) (Nat.zero_le _) verify44_stub)

theorem verify44_spSafe (v : ArithImpl) (V : Variant) : (Impl.MlDsa.X86_64.Fn.verifyEntry "vg_mldsa44_verify_shared" "vg_mldsa44_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa44 0).all (fun i => !isa.writesSp i) = true :=
  entry_spSafe v V _ _ (List.mem_cons_self ..) 0

theorem verify65_stub : stubCalleeG (Impl.MlDsa.X86_64.Verify.entry "s" (Impl.MlDsa.X86_64.Verify.verify vstub Spec.MlDsa.mlDsa65) 0) VecLevel.sse.level stubStack 40 = true := by decide +kernel

/-- `Spec.MlDsa.verify65Api`'s function as emitted over `v` meets its contract in constant time
and returns without secret residue. -/
theorem verify65_scrubbed (v : ArithImpl) (V : Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.verifyEntry "vg_mldsa65_verify_shared" "vg_mldsa65_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa65 0)
      (Spec.MlDsa.verify65Api.contract (X86_64.abi.withFns (Impl.MlDsa.X86_64.Verify.slotNames (primsWith v.code V.callee) Spec.MlDsa.mlDsa65)) 240) 32 :=
  verifyEntry_scrubbed v V _ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (calleeSide_of_fillG (by have hb := FnScrub.verifyBody65_fill v V; unfold Impl.MlDsa.X86_64.Verify.entry; fill_gen) (Nat.zero_le _) verify65_stub)

theorem verify65_spSafe (v : ArithImpl) (V : Variant) : (Impl.MlDsa.X86_64.Fn.verifyEntry "vg_mldsa65_verify_shared" "vg_mldsa65_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa65 0).all (fun i => !isa.writesSp i) = true :=
  entry_spSafe v V _ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) 0

theorem verify87_stub : stubCalleeG (Impl.MlDsa.X86_64.Verify.entry "s" (Impl.MlDsa.X86_64.Verify.verify vstub Spec.MlDsa.mlDsa87) 0) VecLevel.sse.level stubStack 40 = true := by decide +kernel

/-- `Spec.MlDsa.verify87Api`'s function as emitted over `v` meets its contract in constant time
and returns without secret residue. -/
theorem verify87_scrubbed (v : ArithImpl) (V : Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.verifyEntry "vg_mldsa87_verify_shared" "vg_mldsa87_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa87 0)
      (Spec.MlDsa.verify87Api.contract (X86_64.abi.withFns (Impl.MlDsa.X86_64.Verify.slotNames (primsWith v.code V.callee) Spec.MlDsa.mlDsa87)) 240) 32 :=
  verifyEntry_scrubbed v V _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    (calleeSide_of_fillG (by have hb := FnScrub.verifyBody87_fill v V; unfold Impl.MlDsa.X86_64.Verify.entry; fill_gen) (Nat.zero_le _) verify87_stub)

theorem verify87_spSafe (v : ArithImpl) (V : Variant) : (Impl.MlDsa.X86_64.Fn.verifyEntry "vg_mldsa87_verify_shared" "vg_mldsa87_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa87 0).all (fun i => !isa.writesSp i) = true :=
  entry_spSafe v V _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) 0

theorem preparedVerify44_stub : stubCalleeG (Impl.MlDsa.X86_64.Verify.entry "s" (Impl.MlDsa.X86_64.Verify.verify vstub Spec.MlDsa.mlDsa44) 1) VecLevel.sse.level stubStack 40 = true := by decide +kernel

/-- `(Spec.MlDsa.preparedVerifyApi Spec.MlDsa.mlDsa44 "mldsa44" "ML-DSA-44")`'s function as emitted over `v` meets its contract in constant time
and returns without secret residue. -/
theorem preparedVerify44_scrubbed (v : ArithImpl) (V : Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.verifyEntry "vg_mldsa44_verify_prepared_shared" "vg_mldsa44_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa44 1)
      ((Spec.MlDsa.preparedVerifyApi Spec.MlDsa.mlDsa44 "mldsa44" "ML-DSA-44").contract (X86_64.abi.withFns (Impl.MlDsa.X86_64.Verify.slotNames (primsWith v.code V.callee) Spec.MlDsa.mlDsa44)) 240) 32 :=
  preparedVerifyEntry_scrubbed v V _ _ (List.mem_cons_self ..)
    (calleeSide_of_fillG (by have hb := FnScrub.verifyBody44_fill v V; unfold Impl.MlDsa.X86_64.Verify.entry; fill_gen) (Nat.zero_le _) preparedVerify44_stub)

theorem preparedVerify44_spSafe (v : ArithImpl) (V : Variant) : (Impl.MlDsa.X86_64.Fn.verifyEntry "vg_mldsa44_verify_prepared_shared" "vg_mldsa44_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa44 1).all (fun i => !isa.writesSp i) = true :=
  entry_spSafe v V _ _ (List.mem_cons_self ..) 1

theorem preparedVerify65_stub : stubCalleeG (Impl.MlDsa.X86_64.Verify.entry "s" (Impl.MlDsa.X86_64.Verify.verify vstub Spec.MlDsa.mlDsa65) 1) VecLevel.sse.level stubStack 40 = true := by decide +kernel

/-- `(Spec.MlDsa.preparedVerifyApi Spec.MlDsa.mlDsa65 "mldsa65" "ML-DSA-65")`'s function as emitted over `v` meets its contract in constant time
and returns without secret residue. -/
theorem preparedVerify65_scrubbed (v : ArithImpl) (V : Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.verifyEntry "vg_mldsa65_verify_prepared_shared" "vg_mldsa65_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa65 1)
      ((Spec.MlDsa.preparedVerifyApi Spec.MlDsa.mlDsa65 "mldsa65" "ML-DSA-65").contract (X86_64.abi.withFns (Impl.MlDsa.X86_64.Verify.slotNames (primsWith v.code V.callee) Spec.MlDsa.mlDsa65)) 240) 32 :=
  preparedVerifyEntry_scrubbed v V _ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (calleeSide_of_fillG (by have hb := FnScrub.verifyBody65_fill v V; unfold Impl.MlDsa.X86_64.Verify.entry; fill_gen) (Nat.zero_le _) preparedVerify65_stub)

theorem preparedVerify65_spSafe (v : ArithImpl) (V : Variant) : (Impl.MlDsa.X86_64.Fn.verifyEntry "vg_mldsa65_verify_prepared_shared" "vg_mldsa65_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa65 1).all (fun i => !isa.writesSp i) = true :=
  entry_spSafe v V _ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) 1

theorem preparedVerify87_stub : stubCalleeG (Impl.MlDsa.X86_64.Verify.entry "s" (Impl.MlDsa.X86_64.Verify.verify vstub Spec.MlDsa.mlDsa87) 1) VecLevel.sse.level stubStack 40 = true := by decide +kernel

/-- `(Spec.MlDsa.preparedVerifyApi Spec.MlDsa.mlDsa87 "mldsa87" "ML-DSA-87")`'s function as emitted over `v` meets its contract in constant time
and returns without secret residue. -/
theorem preparedVerify87_scrubbed (v : ArithImpl) (V : Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.verifyEntry "vg_mldsa87_verify_prepared_shared" "vg_mldsa87_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa87 1)
      ((Spec.MlDsa.preparedVerifyApi Spec.MlDsa.mlDsa87 "mldsa87" "ML-DSA-87").contract (X86_64.abi.withFns (Impl.MlDsa.X86_64.Verify.slotNames (primsWith v.code V.callee) Spec.MlDsa.mlDsa87)) 240) 32 :=
  preparedVerifyEntry_scrubbed v V _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    (calleeSide_of_fillG (by have hb := FnScrub.verifyBody87_fill v V; unfold Impl.MlDsa.X86_64.Verify.entry; fill_gen) (Nat.zero_le _) preparedVerify87_stub)

theorem preparedVerify87_spSafe (v : ArithImpl) (V : Variant) : (Impl.MlDsa.X86_64.Fn.verifyEntry "vg_mldsa87_verify_prepared_shared" "vg_mldsa87_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa87 1).all (fun i => !isa.writesSp i) = true :=
  entry_spSafe v V _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) 1

theorem verifyMessage44_stub : stubCalleeG (Impl.MlDsa.X86_64.Message.verifyMessageCached "s" (Impl.MlDsa.X86_64.Verify.verify vstub Spec.MlDsa.mlDsa44) Spec.MlDsa.mlDsa44 0) VecLevel.sse.level stubStack 240 = true := by decide +kernel

/-- `(Spec.MlDsa.verifyMessageCachedApi Spec.MlDsa.mlDsa44 "mldsa44" "ML-DSA-44")`'s function as emitted over `v` meets its contract in constant time
and returns without secret residue. -/
theorem verifyMessage44_scrubbed (v : ArithImpl) (V : Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.verifyMessage "vg_mldsa44_verify_message_cached_shared" "vg_mldsa44_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa44 0)
      ((Spec.MlDsa.verifyMessageCachedApi Spec.MlDsa.mlDsa44 "mldsa44" "ML-DSA-44").contract (X86_64.abi.withFns (Impl.MlDsa.X86_64.Verify.slotNames (primsWith v.code V.callee) Spec.MlDsa.mlDsa44)) 400) 32 :=
  verifyMessage_scrubbed v V _ _ (List.mem_cons_self ..)
    (calleeSide_of_fillG (by have hb := FnScrub.verifyBody44_fill v V; unfold Impl.MlDsa.X86_64.Message.verifyMessageCached; fill_gen) (Nat.zero_le _) verifyMessage44_stub)

theorem verifyMessage44_spSafe (v : ArithImpl) (V : Variant) : (Impl.MlDsa.X86_64.Fn.verifyMessage "vg_mldsa44_verify_message_cached_shared" "vg_mldsa44_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa44 0).all (fun i => !isa.writesSp i) = true :=
  message_spSafe v V _ _ (List.mem_cons_self ..) 0

theorem verifyMessage65_stub : stubCalleeG (Impl.MlDsa.X86_64.Message.verifyMessageCached "s" (Impl.MlDsa.X86_64.Verify.verify vstub Spec.MlDsa.mlDsa65) Spec.MlDsa.mlDsa65 0) VecLevel.sse.level stubStack 240 = true := by decide +kernel

/-- `(Spec.MlDsa.verifyMessageCachedApi Spec.MlDsa.mlDsa65 "mldsa65" "ML-DSA-65")`'s function as emitted over `v` meets its contract in constant time
and returns without secret residue. -/
theorem verifyMessage65_scrubbed (v : ArithImpl) (V : Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.verifyMessage "vg_mldsa65_verify_message_cached_shared" "vg_mldsa65_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa65 0)
      ((Spec.MlDsa.verifyMessageCachedApi Spec.MlDsa.mlDsa65 "mldsa65" "ML-DSA-65").contract (X86_64.abi.withFns (Impl.MlDsa.X86_64.Verify.slotNames (primsWith v.code V.callee) Spec.MlDsa.mlDsa65)) 400) 32 :=
  verifyMessage_scrubbed v V _ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (calleeSide_of_fillG (by have hb := FnScrub.verifyBody65_fill v V; unfold Impl.MlDsa.X86_64.Message.verifyMessageCached; fill_gen) (Nat.zero_le _) verifyMessage65_stub)

theorem verifyMessage65_spSafe (v : ArithImpl) (V : Variant) : (Impl.MlDsa.X86_64.Fn.verifyMessage "vg_mldsa65_verify_message_cached_shared" "vg_mldsa65_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa65 0).all (fun i => !isa.writesSp i) = true :=
  message_spSafe v V _ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) 0

theorem verifyMessage87_stub : stubCalleeG (Impl.MlDsa.X86_64.Message.verifyMessageCached "s" (Impl.MlDsa.X86_64.Verify.verify vstub Spec.MlDsa.mlDsa87) Spec.MlDsa.mlDsa87 0) VecLevel.sse.level stubStack 240 = true := by decide +kernel

/-- `(Spec.MlDsa.verifyMessageCachedApi Spec.MlDsa.mlDsa87 "mldsa87" "ML-DSA-87")`'s function as emitted over `v` meets its contract in constant time
and returns without secret residue. -/
theorem verifyMessage87_scrubbed (v : ArithImpl) (V : Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.verifyMessage "vg_mldsa87_verify_message_cached_shared" "vg_mldsa87_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa87 0)
      ((Spec.MlDsa.verifyMessageCachedApi Spec.MlDsa.mlDsa87 "mldsa87" "ML-DSA-87").contract (X86_64.abi.withFns (Impl.MlDsa.X86_64.Verify.slotNames (primsWith v.code V.callee) Spec.MlDsa.mlDsa87)) 400) 32 :=
  verifyMessage_scrubbed v V _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    (calleeSide_of_fillG (by have hb := FnScrub.verifyBody87_fill v V; unfold Impl.MlDsa.X86_64.Message.verifyMessageCached; fill_gen) (Nat.zero_le _) verifyMessage87_stub)

theorem verifyMessage87_spSafe (v : ArithImpl) (V : Variant) : (Impl.MlDsa.X86_64.Fn.verifyMessage "vg_mldsa87_verify_message_cached_shared" "vg_mldsa87_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa87 0).all (fun i => !isa.writesSp i) = true :=
  message_spSafe v V _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) 0

theorem preparedVerifyMessage44_stub : stubCalleeG (Impl.MlDsa.X86_64.Message.verifyMessageCached "s" (Impl.MlDsa.X86_64.Verify.verify vstub Spec.MlDsa.mlDsa44) Spec.MlDsa.mlDsa44 1) VecLevel.sse.level stubStack 240 = true := by decide +kernel

/-- `(Spec.MlDsa.preparedVerifyMessageApi Spec.MlDsa.mlDsa44 "mldsa44" "ML-DSA-44")`'s function as emitted over `v` meets its contract in constant time
and returns without secret residue. -/
theorem preparedVerifyMessage44_scrubbed (v : ArithImpl) (V : Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.verifyMessage "vg_mldsa44_verify_message_prepared_shared" "vg_mldsa44_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa44 1)
      ((Spec.MlDsa.preparedVerifyMessageApi Spec.MlDsa.mlDsa44 "mldsa44" "ML-DSA-44").contract (X86_64.abi.withFns (Impl.MlDsa.X86_64.Verify.slotNames (primsWith v.code V.callee) Spec.MlDsa.mlDsa44)) 400) 32 :=
  preparedVerifyMessage_scrubbed v V _ _ (List.mem_cons_self ..)
    (calleeSide_of_fillG (by have hb := FnScrub.verifyBody44_fill v V; unfold Impl.MlDsa.X86_64.Message.verifyMessageCached; fill_gen) (Nat.zero_le _) preparedVerifyMessage44_stub)

theorem preparedVerifyMessage44_spSafe (v : ArithImpl) (V : Variant) : (Impl.MlDsa.X86_64.Fn.verifyMessage "vg_mldsa44_verify_message_prepared_shared" "vg_mldsa44_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa44 1).all (fun i => !isa.writesSp i) = true :=
  message_spSafe v V _ _ (List.mem_cons_self ..) 1

theorem preparedVerifyMessage65_stub : stubCalleeG (Impl.MlDsa.X86_64.Message.verifyMessageCached "s" (Impl.MlDsa.X86_64.Verify.verify vstub Spec.MlDsa.mlDsa65) Spec.MlDsa.mlDsa65 1) VecLevel.sse.level stubStack 240 = true := by decide +kernel

/-- `(Spec.MlDsa.preparedVerifyMessageApi Spec.MlDsa.mlDsa65 "mldsa65" "ML-DSA-65")`'s function as emitted over `v` meets its contract in constant time
and returns without secret residue. -/
theorem preparedVerifyMessage65_scrubbed (v : ArithImpl) (V : Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.verifyMessage "vg_mldsa65_verify_message_prepared_shared" "vg_mldsa65_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa65 1)
      ((Spec.MlDsa.preparedVerifyMessageApi Spec.MlDsa.mlDsa65 "mldsa65" "ML-DSA-65").contract (X86_64.abi.withFns (Impl.MlDsa.X86_64.Verify.slotNames (primsWith v.code V.callee) Spec.MlDsa.mlDsa65)) 400) 32 :=
  preparedVerifyMessage_scrubbed v V _ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (calleeSide_of_fillG (by have hb := FnScrub.verifyBody65_fill v V; unfold Impl.MlDsa.X86_64.Message.verifyMessageCached; fill_gen) (Nat.zero_le _) preparedVerifyMessage65_stub)

theorem preparedVerifyMessage65_spSafe (v : ArithImpl) (V : Variant) : (Impl.MlDsa.X86_64.Fn.verifyMessage "vg_mldsa65_verify_message_prepared_shared" "vg_mldsa65_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa65 1).all (fun i => !isa.writesSp i) = true :=
  message_spSafe v V _ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) 1

theorem preparedVerifyMessage87_stub : stubCalleeG (Impl.MlDsa.X86_64.Message.verifyMessageCached "s" (Impl.MlDsa.X86_64.Verify.verify vstub Spec.MlDsa.mlDsa87) Spec.MlDsa.mlDsa87 1) VecLevel.sse.level stubStack 240 = true := by decide +kernel

/-- `(Spec.MlDsa.preparedVerifyMessageApi Spec.MlDsa.mlDsa87 "mldsa87" "ML-DSA-87")`'s function as emitted over `v` meets its contract in constant time
and returns without secret residue. -/
theorem preparedVerifyMessage87_scrubbed (v : ArithImpl) (V : Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.verifyMessage "vg_mldsa87_verify_message_prepared_shared" "vg_mldsa87_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa87 1)
      ((Spec.MlDsa.preparedVerifyMessageApi Spec.MlDsa.mlDsa87 "mldsa87" "ML-DSA-87").contract (X86_64.abi.withFns (Impl.MlDsa.X86_64.Verify.slotNames (primsWith v.code V.callee) Spec.MlDsa.mlDsa87)) 400) 32 :=
  preparedVerifyMessage_scrubbed v V _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    (calleeSide_of_fillG (by have hb := FnScrub.verifyBody87_fill v V; unfold Impl.MlDsa.X86_64.Message.verifyMessageCached; fill_gen) (Nat.zero_le _) preparedVerifyMessage87_stub)

theorem preparedVerifyMessage87_spSafe (v : ArithImpl) (V : Variant) : (Impl.MlDsa.X86_64.Fn.verifyMessage "vg_mldsa87_verify_message_prepared_shared" "vg_mldsa87_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa87 1).all (fun i => !isa.writesSp i) = true :=
  message_spSafe v V _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) 1

end VG.Proof.MlDsa.X86_64.VerifyScrub
