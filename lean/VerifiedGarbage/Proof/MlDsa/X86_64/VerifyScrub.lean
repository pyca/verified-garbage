module

public import VerifiedGarbage.Proof.Framework.MatchLen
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
import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Framework.X86_64.GoFramed
import VerifiedGarbage.Proof.Framework.X86_64.ForwardSlotsG
import VerifiedGarbage.Proof.Framework.X86_64.ScrubClearAll
public import VerifiedGarbage.Proof.MlDsa.X86_64.PreparedKey.ExternalMu
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.Verified
public import VerifiedGarbage.Impl.MlDsa.X86_64.Sign.Sign
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.Inst
public import VerifiedGarbage.Spec.MlDsa.Contract
public import VerifiedGarbage.Proof.MlDsa.X86_64.Message.SignFn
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
open VG.Impl.MlDsa (KeyForm)
open VG.Proof.MlDsa.X86_64.FnScrub (stub stubStack vstub vlevel)
open VG.Proof.Sha3.X86_64.Scrub (Variant)
open VG.Proof.MlDsa.X86_64.Verify (primsWith prims_okWith verify_spSafe)
open VG.Proof.MlDsa.X86_64.Message (verifyFn verifyMessage_verified verifyMessage_spSafe
  verifyMessageMatrix_verified)

section
open VG.Impl.MlDsa.X86_64.Verify (Prims Caller viaR slots slotNames)
open VG.Impl.MlDsa.X86_64.Fn (verifyShared)

/-! ## The calls through slots -/

theorem slotted_seqR {sl : List (Nat × String)} {off : Nat} {f g : Nat → Prog isa} (h : ∀ i, Slotted sl off (f i) (g i)) :
    ∀ n a, Slotted sl off (Impl.MlDsa.X86_64.Verify.seqR f a n) (Impl.MlDsa.X86_64.Verify.seqR g a n)
  | 0, _ => .refl _
  | n + 1, a => .seq (h a) (slotted_seqR h n (a + 1))

theorem slotNames_length (P : Prims) (p : Spec.MlDsa.Params) : (slotNames P p).length ≤ 14 := by
  unfold slotNames
  rw [List.length_append]
  refine Nat.add_le_add_left (n := _) (m := 1) ?_ 13
  split
  · exact Nat.zero_le 1
  · exact Nat.le_refl 1

/-- Only ML-DSA-65 samples entries beside blocks of the hash. -/
theorem batches_some (p : Spec.MlDsa.Params) : ∀ b ∈ Impl.MlDsa.X86_64.Verify.batches p, b.m ≠ none → p.ℓ = 5 := by
  unfold Impl.MlDsa.X86_64.Verify.batches
  split
  · simp
  · split
    · exact fun _ _ _ => ‹_›
    · simp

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
  have h₁₂ : ∀ c, Slotted (slotOffs j (slotNames P p)) off (viaR 12 _ c) (slots 104 12 _ c) := fun c =>
    h 12 _ c (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.head _)))))))))))))
  have h₁₃ : p.ℓ = 5 →
      ∀ c, Slotted (slotOffs j (slotNames P p)) off (viaR 13 _ c) (slots 104 13 _ c) := fun hb c => h 13 _ c (by
    unfold slotNames
    rw [ite_eq_right (c := p.ℓ ≠ 5) (not_not_intro hb)]
    exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.tail _ (.head _))))))))))))))
  have dot : ∀ r, Slotted (slotOffs j (slotNames P p)) off (Impl.MlDsa.X86_64.Verify.dot P p r viaR)
      (Impl.MlDsa.X86_64.Verify.dot P p r (slots 104)) := fun r =>
    .seq (.refl _) (h₂ _)
  have key : ∀ i r, Slotted (slotOffs j (slotNames P p)) off (Impl.MlDsa.X86_64.Verify.keyRow P p i r viaR)
      (Impl.MlDsa.X86_64.Verify.keyRow P p i r (slots 104)) := fun i r =>
    .seq (.refl _) (.ite _ (.seq (.refl _) (h₂ _)) (.seq (.seq (.seq (.refl _) (h₈ _)) (.seq (.refl _) (h₀ _))) (dot i)))
  have row : ∀ i r, Slotted (slotOffs j (slotNames P p)) off (Impl.MlDsa.X86_64.Verify.row P p i r viaR)
      (Impl.MlDsa.X86_64.Verify.row P p i r (slots 104)) := fun i r =>
    .seq (key i r) (.seq (.seq (.refl _) (h₁ _)) (.seq (.refl _) (h₄ _)))
  have z : ∀ i, Slotted (slotOffs j (slotNames P p)) off (Impl.MlDsa.X86_64.Verify.zOne P p i viaR)
      (Impl.MlDsa.X86_64.Verify.zOne P p i (slots 104)) := fun i =>
    .seq (.seq (.refl _) (h₇ _)) (.seq (.seq (.refl _) (h₅ _)) (.refl _))
  have samples : Slotted (slotOffs j (slotNames P p)) off (Impl.MlDsa.X86_64.Verify.samples P p viaR)
      (Impl.MlDsa.X86_64.Verify.samples P p (slots 104)) :=
    .seq (.refl _) (.seq (.seq (.refl _) (h₁₂ _)) (.refl _))
  have finish : ∀ d, Slotted (slotOffs j (slotNames P p)) off (Impl.MlDsa.X86_64.Verify.finish P p d viaR)
      (Impl.MlDsa.X86_64.Verify.finish P p d (slots 104)) := fun d => by
    have ab : ∀ d', Slotted (slotOffs j (slotNames P p)) off (Impl.MlDsa.X86_64.Verify.absorbFrom P p d' viaR)
        (Impl.MlDsa.X86_64.Verify.absorbFrom P p d' (slots 104)) := fun _ => .seq (.refl _) (h₉ _)
    refine .seq ?_ (.seq (.seq (.refl _) (h₁₀ _)) (.seq (.seq (.refl _) (h₁₁ _)) (.refl _)))
    unfold Impl.MlDsa.X86_64.Verify.absorbRest
    split
    · exact ab 0
    · exact .seq (.refl _) (.ite _ (ab 0) (ab d))
  have batch : ∀ r e d m, (m ≠ none → p.ℓ = 5) →
      Slotted (slotOffs j (slotNames P p)) off (Impl.MlDsa.X86_64.Verify.batch P p r e d m viaR)
        (Impl.MlDsa.X86_64.Verify.batch P p r e d m (slots 104)) := fun _ _ _ m hm =>
    .seq (.refl _) (.ite _ (.refl _) (match m, hm with
      | none, _ => .seq (.refl _) (.seq (.seq (.refl _) (h₆ _)) (.refl _))
      | some _, hm => .seq (.refl _) (.seq (.seq (.refl _) (h₁₃ (hm (Option.some_ne_none _)) _)) (.refl _))))
  have rest : ∀ bs : List Impl.MlDsa.X86_64.Verify.Batch, (∀ b ∈ bs, b.m ≠ none → p.ℓ = 5) → ∀ r d,
      Slotted (slotOffs j (slotNames P p)) off (Impl.MlDsa.X86_64.Verify.rest P p viaR bs r d)
        (Impl.MlDsa.X86_64.Verify.rest P p (slots 104) bs r d) := fun bs => by
    induction bs with
    | nil => exact fun _ _ d => finish d
    | cons b bs ih =>
      exact fun hb _ _ => .seq (batch _ _ _ _ (hb b (List.mem_cons_self ..)))
        (.seq (slotted_seqR (fun _ => row _ _) _ _)
          (.seq (.refl _) (ih (fun b' h => hb b' (List.mem_cons_of_mem _ h)) _ _)))
  have compute : Slotted (slotOffs j (slotNames P p)) off (Impl.MlDsa.X86_64.Verify.compute P p viaR)
      (Impl.MlDsa.X86_64.Verify.compute P p (slots 104)) :=
    .seq (slotted_seqR (fun i => .seq (.refl _) (h₀ _)) _ _)
      (.seq (.seq (.refl _) (.seq (.seq (.refl _) (h₃ _)) (.seq (.refl _) (h₀ _)))) (.seq (.refl _)
        (rest _ (batches_some p) _ _)))
  exact .seq (.refl _) (.seq (.seq (.refl _) (.seq (.refl _) (.ite _ (.seq (slotted_seqR z _ _)
    (.seq (.refl _) (.ite _ (.seq samples compute) (.refl _)))) (.refl _)))) (.refl _))

theorem entry_slotted (P : Prims) (p : Spec.MlDsa.Params) (n : String) (key : KeyForm) :
    Slotted (slotOffs 11 (slotNames P p)) 0
      (Impl.MlDsa.X86_64.Verify.entry n (Impl.MlDsa.X86_64.Verify.verify P p viaR) key p)
      (Impl.MlDsa.X86_64.Verify.entry n (verifyShared P p) key p) :=
  match key with
  | .encoded => .seq (.refl _) (.call _ _ (body_slotted P p (by decide)))
  | .matrix => .seq (.refl _) (.seq (.refl _) (.ite _ (.call _ _ (body_slotted P p (by decide))) (.refl _)))

theorem message_slotted (P : Prims) (p : Spec.MlDsa.Params) (n : String) (key : KeyForm) :
    Slotted (slotOffs 2 (slotNames P p)) 0
      (Impl.MlDsa.X86_64.Message.verifyMessageCached (.ofVerify P) n (Impl.MlDsa.X86_64.Verify.verify P p viaR) p key viaR)
      (Impl.MlDsa.X86_64.Message.verifyMessageCached (.ofVerify P) n (verifyShared P p) p key (slots 96)) := by
  have h₉ : ∀ c, Slotted (slotOffs 2 (slotNames P p)) 72 (viaR 9 ("vg_keccak_absorb_scratch" ++ P.ksfx) c)
      (slots 96 9 ("vg_keccak_absorb_scratch" ++ P.ksfx) c) := fun _ =>
    .slotR _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
  have h₁₀ : ∀ c, Slotted (slotOffs 2 (slotNames P p)) 72 (viaR 10 ("vg_keccak_pad_scratch" ++ P.ksfx) c)
      (slots 96 10 ("vg_keccak_pad_scratch" ++ P.ksfx) c) := fun _ =>
    .slotR _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
  have h₁₁ : ∀ c, Slotted (slotOffs 2 (slotNames P p)) 72 (viaR 11 ("vg_keccak_squeeze_scratch" ++ P.ksfx) c)
      (slots 96 11 ("vg_keccak_squeeze_scratch" ++ P.ksfx) c) := fun _ =>
    .slotR _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.head _))))))))))))
  have hash : Slotted (slotOffs 2 (slotNames P p)) 72
      (Impl.MlDsa.X86_64.Message.muHash (.ofVerify P) (Impl.MlDsa.verifyWords p key) (.slot Impl.MlDsa.X86_64.Message.fRnd) viaR)
      (Impl.MlDsa.X86_64.Message.muHash (.ofVerify P) (Impl.MlDsa.verifyWords p key) (.slot Impl.MlDsa.X86_64.Message.fRnd) (slots 96)) :=
    .seq (.refl _) (.seq (.seq (.refl _) (h₉ _)) (.seq (.seq (.refl _) (h₉ _)) (.seq (.seq (.refl _) (h₉ _))
      (.seq (.seq (.refl _) (h₉ _)) (.seq (.seq (.refl _) (h₁₀ _)) (.seq (.refl _) (h₁₁ _)))))))
  have call : Slotted (slotOffs 2 (slotNames P p)) 72
      (Impl.MlDsa.X86_64.callFlag .r8 key n (Impl.MlDsa.X86_64.Verify.verify P p viaR))
      (Impl.MlDsa.X86_64.callFlag .r8 key n (verifyShared P p)) :=
    match key with
    | .encoded => .call _ _ (body_slotted P p (by decide))
    | .matrix => .seq (.refl _) (.ite _ (.call _ _ (body_slotted P p (by decide))) (.refl _))
  exact .seq (.refl _) (.ite _ (.seq (.refl _) (.frame _ _ (.seq (.refl _) (.seq hash
    (.seq (.refl _) (.seq (.refl _) call)))))) (.refl _))

/-! ## The bodies, calling each function with its address in `r11` -/

/-- Verification calling each function with its address in `r11` (`viaR`) is
verification over `P.lea`. -/
theorem verify_viaR (P : Prims) {p : Spec.MlDsa.Params} (hp : p ∈ Verify.params) :
    Impl.MlDsa.X86_64.Verify.verify P p viaR = Impl.MlDsa.X86_64.Verify.verify P.lea p := by
  simp only [Verify.params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> rfl

/-- The sponge functions called with their addresses in `r11` are those of `P.lea`. -/
theorem message_viaR (P : Prims) {p : Spec.MlDsa.Params} (hp : p ∈ Verify.params) (n : String) (key : KeyForm) :
    Impl.MlDsa.X86_64.Message.verifyMessageCached (.ofVerify P) n (Impl.MlDsa.X86_64.Verify.verify P p viaR) p key viaR =
      Impl.MlDsa.X86_64.Message.verifyMessageCached (.ofVerify P.lea) n (Impl.MlDsa.X86_64.Verify.verify P.lea p) p key := by
  rw [verify_viaR _ hp]
  rfl

theorem verifyR_spSafe (v : ArithImpl) (V : Variant) {p : Spec.MlDsa.Params} (hp : p ∈ Verify.params) :
    (Impl.MlDsa.X86_64.Verify.verify (primsWith v.code V.callee) p viaR).all (fun i => !isa.writesSp i) = true := by
  rw [verify_viaR _ hp]
  exact verify_spSafe (Lea.verifyPrimsOk (prims_okWith v V.toPermutation)) hp

theorem verifyR_entry (v : ArithImpl) (V : Variant) {p : Spec.MlDsa.Params} (hp : p ∈ Verify.params) (n : String) :
    Verified X86_64.target (Impl.MlDsa.X86_64.Verify.entry n (Impl.MlDsa.X86_64.Verify.verify (primsWith v.code V.callee) p viaR) .encoded p)
      (Spec.MlDsa.verifyContract p X86_64.abi 40) := by
  rw [verify_viaR _ hp]
  exact Message.verifyEntry_verifiedOf (Lea.verifyPrimsOk (prims_okWith v V.toPermutation)) hp n

theorem verifyR_matrixEntry (v : ArithImpl) (V : Variant) {p : Spec.MlDsa.Params} (hp : p ∈ Verify.params)
    (n : String) :
    Verified X86_64.target (Impl.MlDsa.X86_64.Verify.entry n (Impl.MlDsa.X86_64.Verify.verify (primsWith v.code V.callee) p viaR) .matrix p)
      (Spec.MlDsa.matrixVerifyContract p X86_64.abi 40) := by
  rw [verify_viaR _ hp]
  exact Message.verifyMatrixEntry_verifiedOf (Lea.verifyPrimsOk (prims_okWith v V.toPermutation)) hp n

/-- The code of `Fn.verifyMessage` under its slots, calling each function with its address in `r11`. -/
abbrev messageR (v : ArithImpl) (V : Variant) (n : String) (p : Spec.MlDsa.Params) (key : KeyForm) : Prog isa :=
  Impl.MlDsa.X86_64.Message.verifyMessageCached (.ofVerify (primsWith v.code V.callee)) n
    (Impl.MlDsa.X86_64.Verify.verify (primsWith v.code V.callee) p viaR) p key viaR

theorem messageR_spSafe (v : ArithImpl) (V : Variant) {p : Spec.MlDsa.Params} (hp : p ∈ Verify.params) (n : String)
    (key : KeyForm) : (messageR v V n p key).all (fun i => !isa.writesSp i) = true := by
  have C := Lea.verifyPrimsOk (prims_okWith v V.toPermutation)
  rw [messageR, message_viaR _ hp]
  exact verifyMessage_spSafe C.keccak (verify_spSafe C hp) key

theorem verifyR_message (v : ArithImpl) (V : Variant) {p : Spec.MlDsa.Params} {n : String} (hp : p ∈ Message.params) :
    Verified X86_64.target (messageR v V n p .encoded)
      (Spec.MlDsa.verifyMessageCachedContract p X86_64.abi 240) := by
  have C := Lea.verifyPrimsOk (prims_okWith v V.toPermutation)
  rw [messageR, message_viaR _ hp]
  exact verifyMessage_verified C.keccak (Message.verifyFnOf C hp) hp

theorem verifyR_messageMatrix (v : ArithImpl) (V : Variant) {p : Spec.MlDsa.Params} {n : String}
    (hp : p ∈ Message.params) :
    Verified X86_64.target (messageR v V n p .matrix)
      (Spec.MlDsa.matrixVerifyMessageContract p X86_64.abi 240) := by
  have C := Lea.verifyPrimsOk (prims_okWith v V.toPermutation)
  rw [messageR, message_viaR _ hp]
  exact verifyMessageMatrix_verified C.keccak (Message.verifyFnOf C hp) hp

/-! ## The functions as emitted -/

variable (v : ArithImpl) (V : Variant) {p : Spec.MlDsa.Params} (e n : String)

theorem bytes_of {m₁ m₂ : Mem} {q : Addr} {N k : Nat} (hk : k ≤ N)
    (h : ∀ a, Region.Contains ⟨q, N⟩ a 1 → m₁ a = m₂ a) : Spec.Sha3.bytesAt m₂ q k = Spec.Sha3.bytesAt m₁ q k :=
  Proof.MlDsa.X86_64.Scrub.bytesAt_of hk h

theorem pk_le : p.pkLen ≤ Spec.MlDsa.matrixPublicKeyBytes p :=
  len_le_size p p.pkLen .matrix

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

/-- `Fn.verifyEntry` over `v`, of an encoded key, meets its contract in constant time and returns without
secret residue. -/
theorem verifyEntry_scrubbed (hp : p ∈ Verify.params)
    (hs : calleeSide (Impl.MlDsa.X86_64.Verify.entry n (Impl.MlDsa.X86_64.Verify.verify (primsWith v.code V.callee) p viaR) .encoded p)
      (vlevel v V).level 40 = true) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.verifyEntry e n (vlevel v V) (primsWith v.code V.callee) p .encoded)
      (Spec.MlDsa.verifyContract p (X86_64.abi.withFns (slotNames (primsWith v.code V.callee) p)) 400) 32 := by
  refine goVerifiedScrubbedSlottedRShared (sig := Spec.MlDsa.verifySig p) (stack := 40) (N := 384) (bytes := 200) (j := 11) (vlevel v V)
    (verifyR_entry v V hp n) (entry_slotted _ p n .encoded)
    (Proof.MlDsa.X86_64.Message.verifyEntry_spSafe (verifyR_spSafe v V hp) .encoded)
    hs (by show 4 ≤ 6; decide) rfl
    ⟨Nat.mul_le_mul_left 8 (Nat.add_le_add_left (slotNames_length (primsWith v.code V.callee) p) 11), by decide, by decide⟩
    (by decide) (fun vs m₁ m₂ hl hb h => ?_) (fun vs m₁ m₂ m' r hl hp hb h => ?_)
    (fun vs m m₁ m₂ r hl hp hb h => ?_) (Verify.verify_sat400 p hp) (fun f hf vs m₁ m₂ hl hp hb _ => ?_)
  · match_len vs, hl with
    | [pk, mu, sig, sc], _ =>
      exact h
  · match_len vs, hl with
    | [pk, mu, sig, sc], _ =>
      simp only [Spec.MlDsa.verifySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have h' : Vmu p (Spec.Sha3.bytesAt m₁ pk p.pkLen) (Spec.Sha3.bytesAt m₁ mu 64)
        (Spec.Sha3.bytesAt m₁ sig p.sigLen) r := h
      show Vmu p (Spec.Sha3.bytesAt m₂ pk p.pkLen) (Spec.Sha3.bytesAt m₂ mu 64)
        (Spec.Sha3.bytesAt m₂ sig p.sigLen) r
      rw [bytes_of (Nat.le_refl _) hb.1, bytes_of (Nat.le_refl _) hb.2.1, bytes_of (Nat.le_refl _) hb.2.2.1]
      exact h'
  · match_len vs, hl with
    | [pk, mu, sig, sc], _ => exact h
  · obtain rfl := Option.some.inj hf
    match_len vs, hl with
    | [pk, mu, sig, sc], _ =>
      simp only [Spec.MlDsa.verifySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Spec.MlDsa.leakBytes (Spec.Sha3.bytesAt m₁ pk p.pkLen ++ Spec.Sha3.bytesAt m₁ mu 64 ++
          Spec.Sha3.bytesAt m₁ sig p.sigLen) =
        Spec.MlDsa.leakBytes (Spec.Sha3.bytesAt m₂ pk p.pkLen ++ Spec.Sha3.bytesAt m₂ mu 64 ++
          Spec.Sha3.bytesAt m₂ sig p.sigLen)
      rw [bytes_of (Nat.le_refl _) hb.1, bytes_of (Nat.le_refl _) hb.2.1, bytes_of (Nat.le_refl _) hb.2.2.1]

/-- `Fn.verifyEntry` over `v`, of a matrix key, meets its contract in constant time and returns without
secret residue. -/
theorem matrixVerifyEntry_scrubbed (hp : p ∈ Verify.params)
    (hs : calleeSide (Impl.MlDsa.X86_64.Verify.entry n (Impl.MlDsa.X86_64.Verify.verify (primsWith v.code V.callee) p viaR) .matrix p)
      (vlevel v V).level 40 = true) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.verifyEntry e n (vlevel v V) (primsWith v.code V.callee) p .matrix)
      (Spec.MlDsa.matrixVerifyContract p (X86_64.abi.withFns (slotNames (primsWith v.code V.callee) p)) 400) 32 := by
  refine goVerifiedScrubbedSlottedRShared (sig := Spec.MlDsa.matrixVerifySig p) (stack := 40) (N := 384) (bytes := 200) (j := 11) (vlevel v V)
    (verifyR_matrixEntry v V hp n) (entry_slotted _ p n .matrix)
    (Proof.MlDsa.X86_64.Message.verifyEntry_spSafe (verifyR_spSafe v V hp) .matrix)
    hs (by show 4 ≤ 6; decide) rfl
    ⟨Nat.mul_le_mul_left 8 (Nat.add_le_add_left (slotNames_length (primsWith v.code V.callee) p) 11), by decide, by decide⟩
    (by decide) (fun vs m₁ m₂ hl hb h => ?_) (fun vs m₁ m₂ m' r hl hp hb h => ?_)
    (fun vs m m₁ m₂ r hl hp hb h => ?_) (Verify.matrixVerify_sat400 hp) (fun f hf vs m₁ m₂ hl hp hb _ => ?_)
  · match_len vs, hl with
    | [pk, mu, sig, sc], _ =>
      simp only [Spec.MlDsa.matrixVerifySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      exact PublicHolds.congr (k := .matrix) (bytes_of (Nat.le_refl _) hb.1) h
  · match_len vs, hl with
    | [pk, mu, sig, sc], _ =>
      simp only [Spec.MlDsa.matrixVerifySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have h' : Vmu p (Spec.Sha3.bytesAt m₁ pk p.pkLen) (Spec.Sha3.bytesAt m₁ mu 64)
        (Spec.Sha3.bytesAt m₁ sig p.sigLen) r := h
      show Vmu p (Spec.Sha3.bytesAt m₂ pk p.pkLen) (Spec.Sha3.bytesAt m₂ mu 64)
        (Spec.Sha3.bytesAt m₂ sig p.sigLen) r
      rw [bytes_of pk_le hb.1, bytes_of (Nat.le_refl _) hb.2.1, bytes_of (Nat.le_refl _) hb.2.2.1]
      exact h'
  · match_len vs, hl with
    | [pk, mu, sig, sc], _ => exact h
  · obtain rfl := Option.some.inj hf
    match_len vs, hl with
    | [pk, mu, sig, sc], _ =>
      simp only [Spec.MlDsa.matrixVerifySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      refine matrixLeak_congr (bytes_of (Nat.le_refl _) hb.1) ?_
      show Spec.MlDsa.leakBytes (Spec.Sha3.bytesAt m₁ pk p.pkLen ++ Spec.Sha3.bytesAt m₁ mu 64 ++
          Spec.Sha3.bytesAt m₁ sig p.sigLen) =
        Spec.MlDsa.leakBytes (Spec.Sha3.bytesAt m₂ pk p.pkLen ++ Spec.Sha3.bytesAt m₂ mu 64 ++
          Spec.Sha3.bytesAt m₂ sig p.sigLen)
      rw [bytes_of pk_le hb.1, bytes_of (Nat.le_refl _) hb.2.1, bytes_of (Nat.le_refl _) hb.2.2.1]

/-- `Fn.verifyMessage` over `v`, of an encoded key, meets its contract in constant time and returns without
secret residue. -/
theorem verifyMessage_scrubbed (hp : p ∈ Message.params)
    (hs : calleeSide (messageR v V n p .encoded) (vlevel v V).level 240 = true) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.verifyMessage e n (vlevel v V) (primsWith v.code V.callee) p .encoded)
      (Spec.MlDsa.verifyMessageCachedContract p (X86_64.abi.withFns (slotNames (primsWith v.code V.callee) p)) 400) 32 := by
  refine (scrubber_shared (vlevel v V) (n := 384) (by decide)).goSlottedG (sig := Spec.MlDsa.verifyMessageCachedSig p) (stack := 240) (bytes := 136)
    (verifyR_message v V hp) (message_slotted _ p n .encoded)
    (messageR_spSafe v V hp n .encoded)
    hs (by show 6 ≤ 8; decide) 
    ⟨Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.add_le_add_left (slotNames_length (primsWith v.code V.callee) p) 2)) (by decide),
      by decide, by decide⟩
    (fun vs m₁ m₂ hl hb _ h => ?_) (fun vs m₁ m₂ m' r hl hp hb _ h => ?_)
    (fun vs m m₁ m₂ r hl hp hb h => ?_) (Message.verifyMessage_sat hp) (fun f hf vs m₁ m₂ hl hp hb _ => ?_)
  · match_len vs, hl with
    | [pk, msg, msgLen, ctx, ctxLen, sig, sc, tr], _ =>
      simp only [Spec.MlDsa.verifyMessageCachedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Spec.Sha3.bytesAt m₂ tr 64 = Spec.MlDsa.pkTr (Spec.Sha3.bytesAt m₂ pk p.pkLen)
      rw [bytes_of (Nat.le_refl _) hb.2.2.2.2.2, bytes_of (Nat.le_refl _) hb.1]
      exact h
  · match_len vs, hl with
    | [pk, msg, msgLen, ctx, ctxLen, sig, sc, tr], _ =>
      simp only [Spec.MlDsa.verifyMessageCachedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have h' : Vmsg p (Spec.Sha3.bytesAt m₁ pk p.pkLen) (Spec.Sha3.bytesAt m₁ msg msgLen.toNat)
        (Spec.Sha3.bytesAt m₁ ctx ctxLen.toNat) (Spec.Sha3.bytesAt m₁ sig p.sigLen) r := h
      show Vmsg p (Spec.Sha3.bytesAt m₂ pk p.pkLen) (Spec.Sha3.bytesAt m₂ msg msgLen.toNat)
        (Spec.Sha3.bytesAt m₂ ctx ctxLen.toNat) (Spec.Sha3.bytesAt m₂ sig p.sigLen) r
      rw [bytes_of (Nat.le_refl _) hb.1, bytes_of (Nat.le_refl _) hb.2.1, bytes_of (Nat.le_refl _) hb.2.2.1, bytes_of (Nat.le_refl _) hb.2.2.2.1]
      exact h'
  · match_len vs, hl with
    | [pk, msg, msgLen, ctx, ctxLen, sig, sc, tr], _ => exact h
  · obtain rfl := Option.some.inj hf
    match_len vs, hl with
    | [pk, msg, msgLen, ctx, ctxLen, sig, sc, tr], _ =>
      simp only [Spec.MlDsa.verifyMessageCachedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Spec.MlDsa.leakBytes (Spec.Sha3.bytesAt m₁ pk p.pkLen ++ Spec.Sha3.bytesAt m₁ msg msgLen.toNat ++
          Spec.Sha3.bytesAt m₁ ctx ctxLen.toNat ++ Spec.Sha3.bytesAt m₁ sig p.sigLen) =
        Spec.MlDsa.leakBytes (Spec.Sha3.bytesAt m₂ pk p.pkLen ++ Spec.Sha3.bytesAt m₂ msg msgLen.toNat ++
          Spec.Sha3.bytesAt m₂ ctx ctxLen.toNat ++ Spec.Sha3.bytesAt m₂ sig p.sigLen)
      rw [bytes_of (Nat.le_refl _) hb.1, bytes_of (Nat.le_refl _) hb.2.1, bytes_of (Nat.le_refl _) hb.2.2.1, bytes_of (Nat.le_refl _) hb.2.2.2.1]

/-- `Fn.verifyMessage` over `v`, of a matrix key, meets its contract in constant time and returns without
secret residue. -/
theorem matrixVerifyMessage_scrubbed (hp : p ∈ Message.params)
    (hs : calleeSide (messageR v V n p .matrix) (vlevel v V).level 240 = true) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.verifyMessage e n (vlevel v V) (primsWith v.code V.callee) p .matrix)
      (Spec.MlDsa.matrixVerifyMessageContract p (X86_64.abi.withFns (slotNames (primsWith v.code V.callee) p)) 400) 32 := by
  refine (scrubber_shared (vlevel v V) (n := 384) (by decide)).goSlottedG (sig := Spec.MlDsa.matrixVerifyMessageSig p) (stack := 240) (bytes := 136)
    (verifyR_messageMatrix v V hp) (message_slotted _ p n .matrix)
    (messageR_spSafe v V hp n .matrix)
    hs (by show 6 ≤ 8; decide) 
    ⟨Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.add_le_add_left (slotNames_length (primsWith v.code V.callee) p) 2)) (by decide),
      by decide, by decide⟩
    (fun vs m₁ m₂ hl hb _ h => ?_) (fun vs m₁ m₂ m' r hl hp hb _ h => ?_)
    (fun vs m m₁ m₂ r hl hp hb h => ?_) (Message.verifyMessageMatrix_sat hp) (fun f hf vs m₁ m₂ hl hp hb _ => ?_)
  · match_len vs, hl with
    | [pk, msg, msgLen, ctx, ctxLen, sig, sc, tr], _ =>
      simp only [Spec.MlDsa.matrixVerifyMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      obtain ⟨h₁, h₂⟩ := h
      refine ⟨PublicHolds.congr (k := .matrix) (bytes_of (Nat.le_refl _) hb.1) h₁, ?_⟩
      show Spec.Sha3.bytesAt m₂ tr 64 = Spec.MlDsa.pkTr (Spec.Sha3.bytesAt m₂ pk p.pkLen)
      rw [bytes_of (Nat.le_refl _) hb.2.2.2.2.2, bytes_of pk_le hb.1]
      exact h₂
  · match_len vs, hl with
    | [pk, msg, msgLen, ctx, ctxLen, sig, sc, tr], _ =>
      simp only [Spec.MlDsa.matrixVerifyMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have h' : Vmsg p (Spec.Sha3.bytesAt m₁ pk p.pkLen) (Spec.Sha3.bytesAt m₁ msg msgLen.toNat)
        (Spec.Sha3.bytesAt m₁ ctx ctxLen.toNat) (Spec.Sha3.bytesAt m₁ sig p.sigLen) r := h
      show Vmsg p (Spec.Sha3.bytesAt m₂ pk p.pkLen) (Spec.Sha3.bytesAt m₂ msg msgLen.toNat)
        (Spec.Sha3.bytesAt m₂ ctx ctxLen.toNat) (Spec.Sha3.bytesAt m₂ sig p.sigLen) r
      rw [bytes_of pk_le hb.1, bytes_of (Nat.le_refl _) hb.2.1, bytes_of (Nat.le_refl _) hb.2.2.1, bytes_of (Nat.le_refl _) hb.2.2.2.1]
      exact h'
  · match_len vs, hl with
    | [pk, msg, msgLen, ctx, ctxLen, sig, sc, tr], _ => exact h
  · obtain rfl := Option.some.inj hf
    match_len vs, hl with
    | [pk, msg, msgLen, ctx, ctxLen, sig, sc, tr], _ =>
      simp only [Spec.MlDsa.matrixVerifyMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      refine matrixLeak_congr (bytes_of (Nat.le_refl _) hb.1) ?_
      show Spec.MlDsa.leakBytes (Spec.Sha3.bytesAt m₁ pk p.pkLen ++ Spec.Sha3.bytesAt m₁ msg msgLen.toNat ++
          Spec.Sha3.bytesAt m₁ ctx ctxLen.toNat ++ Spec.Sha3.bytesAt m₁ sig p.sigLen) =
        Spec.MlDsa.leakBytes (Spec.Sha3.bytesAt m₂ pk p.pkLen ++ Spec.Sha3.bytesAt m₂ msg msgLen.toNat ++
          Spec.Sha3.bytesAt m₂ ctx ctxLen.toNat ++ Spec.Sha3.bytesAt m₂ sig p.sigLen)
      rw [bytes_of pk_le hb.1, bytes_of (Nat.le_refl _) hb.2.1, bytes_of (Nat.le_refl _) hb.2.2.1, bytes_of (Nat.le_refl _) hb.2.2.2.1]

theorem entry_spSafe (hp : p ∈ Verify.params) (key : KeyForm) :
    (Impl.MlDsa.X86_64.Fn.verifyEntry e n (vlevel v V) (primsWith v.code V.callee) p key).all (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe <| scrubAllShared_spSafe (forwardAt_spSafe ((entry_slotted _ p n key).all (fun _ => rfl)
    (Proof.MlDsa.X86_64.Message.verifyEntry_spSafe (verifyR_spSafe v V hp) key)))

theorem message_spSafe (hp : p ∈ Verify.params) (key : KeyForm) :
    (Impl.MlDsa.X86_64.Fn.verifyMessage e n (vlevel v V) (primsWith v.code V.callee) p key).all (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe <| scrubAllShared_spSafe (forwardS_spSafeG ((message_slotted _ p n key).all (fun _ => rfl)
    (messageR_spSafe v V hp n key)))

end

theorem verify44_stub : stubCalleeG (Impl.MlDsa.X86_64.Verify.entry "s" (Impl.MlDsa.X86_64.Verify.verify vstub Spec.MlDsa.mlDsa44) .encoded Spec.MlDsa.mlDsa44) VecLevel.sse.level stubStack 40 = true := by decide +kernel

/-- `Spec.MlDsa.verify44Api`'s function as emitted over `v` meets its contract in constant time
and returns without secret residue. -/
theorem verify44_scrubbed (v : ArithImpl) (V : Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.verifyEntry "vg_mldsa44_verify_shared" "vg_mldsa44_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa44 .encoded)
      (Spec.MlDsa.verify44Api.contract (X86_64.abi.withFns (Impl.MlDsa.X86_64.Verify.slotNames (primsWith v.code V.callee) Spec.MlDsa.mlDsa44)) 400) 32 :=
  verifyEntry_scrubbed v V _ _ (List.mem_cons_self ..)
    (calleeSide_of_fillG (by have hb := FnScrub.verifyBody44_fill v V; unfold Impl.MlDsa.X86_64.Verify.entry Impl.MlDsa.X86_64.callFlag; fill_gen) (Nat.zero_le _) verify44_stub)

theorem verify44_spSafe (v : ArithImpl) (V : Variant) : (Impl.MlDsa.X86_64.Fn.verifyEntry "vg_mldsa44_verify_shared" "vg_mldsa44_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa44 .encoded).all (fun i => !isa.writesSp i) = true :=
  entry_spSafe v V _ _ (List.mem_cons_self ..) .encoded

theorem verify65_stub : stubCalleeG (Impl.MlDsa.X86_64.Verify.entry "s" (Impl.MlDsa.X86_64.Verify.verify vstub Spec.MlDsa.mlDsa65) .encoded Spec.MlDsa.mlDsa65) VecLevel.sse.level stubStack 40 = true := by decide +kernel

/-- `Spec.MlDsa.verify65Api`'s function as emitted over `v` meets its contract in constant time
and returns without secret residue. -/
theorem verify65_scrubbed (v : ArithImpl) (V : Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.verifyEntry "vg_mldsa65_verify_shared" "vg_mldsa65_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa65 .encoded)
      (Spec.MlDsa.verify65Api.contract (X86_64.abi.withFns (Impl.MlDsa.X86_64.Verify.slotNames (primsWith v.code V.callee) Spec.MlDsa.mlDsa65)) 400) 32 :=
  verifyEntry_scrubbed v V _ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (calleeSide_of_fillG (by have hb := FnScrub.verifyBody65_fill v V; unfold Impl.MlDsa.X86_64.Verify.entry Impl.MlDsa.X86_64.callFlag; fill_gen) (Nat.zero_le _) verify65_stub)

theorem verify65_spSafe (v : ArithImpl) (V : Variant) : (Impl.MlDsa.X86_64.Fn.verifyEntry "vg_mldsa65_verify_shared" "vg_mldsa65_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa65 .encoded).all (fun i => !isa.writesSp i) = true :=
  entry_spSafe v V _ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) .encoded

theorem verify87_stub : stubCalleeG (Impl.MlDsa.X86_64.Verify.entry "s" (Impl.MlDsa.X86_64.Verify.verify vstub Spec.MlDsa.mlDsa87) .encoded Spec.MlDsa.mlDsa87) VecLevel.sse.level stubStack 40 = true := by decide +kernel

/-- `Spec.MlDsa.verify87Api`'s function as emitted over `v` meets its contract in constant time
and returns without secret residue. -/
theorem verify87_scrubbed (v : ArithImpl) (V : Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.verifyEntry "vg_mldsa87_verify_shared" "vg_mldsa87_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa87 .encoded)
      (Spec.MlDsa.verify87Api.contract (X86_64.abi.withFns (Impl.MlDsa.X86_64.Verify.slotNames (primsWith v.code V.callee) Spec.MlDsa.mlDsa87)) 400) 32 :=
  verifyEntry_scrubbed v V _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    (calleeSide_of_fillG (by have hb := FnScrub.verifyBody87_fill v V; unfold Impl.MlDsa.X86_64.Verify.entry Impl.MlDsa.X86_64.callFlag; fill_gen) (Nat.zero_le _) verify87_stub)

theorem verify87_spSafe (v : ArithImpl) (V : Variant) : (Impl.MlDsa.X86_64.Fn.verifyEntry "vg_mldsa87_verify_shared" "vg_mldsa87_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa87 .encoded).all (fun i => !isa.writesSp i) = true :=
  entry_spSafe v V _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) .encoded

theorem matrixVerify44_stub : stubCalleeG (Impl.MlDsa.X86_64.Verify.entry "s" (Impl.MlDsa.X86_64.Verify.verify vstub Spec.MlDsa.mlDsa44) .matrix Spec.MlDsa.mlDsa44) VecLevel.sse.level stubStack 40 = true := by decide +kernel

/-- `Spec.MlDsa.matrixVerify44Api`'s function as emitted over `v` meets its contract in constant time
and returns without secret residue. -/
theorem matrixVerify44_scrubbed (v : ArithImpl) (V : Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.verifyEntry "vg_mldsa44_verify_prepared_matrix_shared" "vg_mldsa44_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa44 .matrix)
      (Spec.MlDsa.matrixVerify44Api.contract (X86_64.abi.withFns (Impl.MlDsa.X86_64.Verify.slotNames (primsWith v.code V.callee) Spec.MlDsa.mlDsa44)) 400) 32 :=
  matrixVerifyEntry_scrubbed v V _ _ (List.mem_cons_self ..)
    (calleeSide_of_fillG (by have hb := FnScrub.verifyBody44_fill v V; unfold Impl.MlDsa.X86_64.Verify.entry Impl.MlDsa.X86_64.callFlag; fill_gen) (Nat.zero_le _) matrixVerify44_stub)

theorem matrixVerify44_spSafe (v : ArithImpl) (V : Variant) : (Impl.MlDsa.X86_64.Fn.verifyEntry "vg_mldsa44_verify_prepared_matrix_shared" "vg_mldsa44_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa44 .matrix).all (fun i => !isa.writesSp i) = true :=
  entry_spSafe v V _ _ (List.mem_cons_self ..) .matrix

theorem matrixVerify65_stub : stubCalleeG (Impl.MlDsa.X86_64.Verify.entry "s" (Impl.MlDsa.X86_64.Verify.verify vstub Spec.MlDsa.mlDsa65) .matrix Spec.MlDsa.mlDsa65) VecLevel.sse.level stubStack 40 = true := by decide +kernel

/-- `Spec.MlDsa.matrixVerify65Api`'s function as emitted over `v` meets its contract in constant time
and returns without secret residue. -/
theorem matrixVerify65_scrubbed (v : ArithImpl) (V : Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.verifyEntry "vg_mldsa65_verify_prepared_matrix_shared" "vg_mldsa65_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa65 .matrix)
      (Spec.MlDsa.matrixVerify65Api.contract (X86_64.abi.withFns (Impl.MlDsa.X86_64.Verify.slotNames (primsWith v.code V.callee) Spec.MlDsa.mlDsa65)) 400) 32 :=
  matrixVerifyEntry_scrubbed v V _ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (calleeSide_of_fillG (by have hb := FnScrub.verifyBody65_fill v V; unfold Impl.MlDsa.X86_64.Verify.entry Impl.MlDsa.X86_64.callFlag; fill_gen) (Nat.zero_le _) matrixVerify65_stub)

theorem matrixVerify65_spSafe (v : ArithImpl) (V : Variant) : (Impl.MlDsa.X86_64.Fn.verifyEntry "vg_mldsa65_verify_prepared_matrix_shared" "vg_mldsa65_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa65 .matrix).all (fun i => !isa.writesSp i) = true :=
  entry_spSafe v V _ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) .matrix

theorem matrixVerify87_stub : stubCalleeG (Impl.MlDsa.X86_64.Verify.entry "s" (Impl.MlDsa.X86_64.Verify.verify vstub Spec.MlDsa.mlDsa87) .matrix Spec.MlDsa.mlDsa87) VecLevel.sse.level stubStack 40 = true := by decide +kernel

/-- `Spec.MlDsa.matrixVerify87Api`'s function as emitted over `v` meets its contract in constant time
and returns without secret residue. -/
theorem matrixVerify87_scrubbed (v : ArithImpl) (V : Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.verifyEntry "vg_mldsa87_verify_prepared_matrix_shared" "vg_mldsa87_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa87 .matrix)
      (Spec.MlDsa.matrixVerify87Api.contract (X86_64.abi.withFns (Impl.MlDsa.X86_64.Verify.slotNames (primsWith v.code V.callee) Spec.MlDsa.mlDsa87)) 400) 32 :=
  matrixVerifyEntry_scrubbed v V _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    (calleeSide_of_fillG (by have hb := FnScrub.verifyBody87_fill v V; unfold Impl.MlDsa.X86_64.Verify.entry Impl.MlDsa.X86_64.callFlag; fill_gen) (Nat.zero_le _) matrixVerify87_stub)

theorem matrixVerify87_spSafe (v : ArithImpl) (V : Variant) : (Impl.MlDsa.X86_64.Fn.verifyEntry "vg_mldsa87_verify_prepared_matrix_shared" "vg_mldsa87_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa87 .matrix).all (fun i => !isa.writesSp i) = true :=
  entry_spSafe v V _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) .matrix

theorem muHash_eq (v : ArithImpl) (K : Impl.Sha3.X86_64.Stream.Callee) (W : Nat) :
    Impl.MlDsa.X86_64.Message.muHash (.ofVerify (primsWith v.code K)) W (.slot Impl.MlDsa.X86_64.Message.fRnd) Impl.MlDsa.X86_64.Verify.viaR =
      fillCallsG (FnScrub.sigmaKR v.code K)
        (Impl.MlDsa.X86_64.Message.muHash (.ofVerify vstub) W (.slot Impl.MlDsa.X86_64.Message.fRnd)) := by
  kernel_rfl

/-- The message's hash over `V`'s permutation is its code over the stub with its functions. -/
theorem muHash_fill (v : ArithImpl) (V : Variant) (W : Nat) :
    FillG (vlevel v V).level stubStack
      (Impl.MlDsa.X86_64.Message.muHash (.ofVerify vstub) W (.slot Impl.MlDsa.X86_64.Message.fRnd))
      (Impl.MlDsa.X86_64.Message.muHash (.ofVerify (primsWith v.code V.callee)) W
        (.slot Impl.MlDsa.X86_64.Message.fRnd) Impl.MlDsa.X86_64.Verify.viaR) :=
  (muHash_eq v V.callee W) ▸ fillG_of (FnScrub.sigmaKR_side v V) _

theorem verifyMessage44_stub : stubCalleeG (Impl.MlDsa.X86_64.Message.verifyMessageCached (.ofVerify vstub) "s" (Impl.MlDsa.X86_64.Verify.verify vstub Spec.MlDsa.mlDsa44) Spec.MlDsa.mlDsa44 .encoded) VecLevel.sse.level stubStack 240 = true := by decide +kernel

/-- `(Spec.MlDsa.verifyMessageCachedApi Spec.MlDsa.mlDsa44 "mldsa44" "ML-DSA-44")`'s function as emitted over `v` meets its contract in constant time
and returns without secret residue. -/
theorem verifyMessage44_scrubbed (v : ArithImpl) (V : Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.verifyMessage "vg_mldsa44_verify_message_cached_shared" "vg_mldsa44_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa44 .encoded)
      ((Spec.MlDsa.verifyMessageCachedApi Spec.MlDsa.mlDsa44 "mldsa44" "ML-DSA-44").contract (X86_64.abi.withFns (Impl.MlDsa.X86_64.Verify.slotNames (primsWith v.code V.callee) Spec.MlDsa.mlDsa44)) 400) 32 :=
  verifyMessage_scrubbed v V _ _ (List.mem_cons_self ..)
    (calleeSide_of_fillG (by have hb := FnScrub.verifyBody44_fill v V; have hm := muHash_fill v V (Impl.MlDsa.verifyWords Spec.MlDsa.mlDsa44 .encoded); unfold messageR Impl.MlDsa.X86_64.Message.verifyMessageCached Impl.MlDsa.X86_64.callFlag; fill_gen) (Nat.zero_le _) verifyMessage44_stub)

theorem verifyMessage44_spSafe (v : ArithImpl) (V : Variant) : (Impl.MlDsa.X86_64.Fn.verifyMessage "vg_mldsa44_verify_message_cached_shared" "vg_mldsa44_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa44 .encoded).all (fun i => !isa.writesSp i) = true :=
  message_spSafe v V _ _ (List.mem_cons_self ..) .encoded

theorem verifyMessage65_stub : stubCalleeG (Impl.MlDsa.X86_64.Message.verifyMessageCached (.ofVerify vstub) "s" (Impl.MlDsa.X86_64.Verify.verify vstub Spec.MlDsa.mlDsa65) Spec.MlDsa.mlDsa65 .encoded) VecLevel.sse.level stubStack 240 = true := by decide +kernel

/-- `(Spec.MlDsa.verifyMessageCachedApi Spec.MlDsa.mlDsa65 "mldsa65" "ML-DSA-65")`'s function as emitted over `v` meets its contract in constant time
and returns without secret residue. -/
theorem verifyMessage65_scrubbed (v : ArithImpl) (V : Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.verifyMessage "vg_mldsa65_verify_message_cached_shared" "vg_mldsa65_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa65 .encoded)
      ((Spec.MlDsa.verifyMessageCachedApi Spec.MlDsa.mlDsa65 "mldsa65" "ML-DSA-65").contract (X86_64.abi.withFns (Impl.MlDsa.X86_64.Verify.slotNames (primsWith v.code V.callee) Spec.MlDsa.mlDsa65)) 400) 32 :=
  verifyMessage_scrubbed v V _ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (calleeSide_of_fillG (by have hb := FnScrub.verifyBody65_fill v V; have hm := muHash_fill v V (Impl.MlDsa.verifyWords Spec.MlDsa.mlDsa65 .encoded); unfold messageR Impl.MlDsa.X86_64.Message.verifyMessageCached Impl.MlDsa.X86_64.callFlag; fill_gen) (Nat.zero_le _) verifyMessage65_stub)

theorem verifyMessage65_spSafe (v : ArithImpl) (V : Variant) : (Impl.MlDsa.X86_64.Fn.verifyMessage "vg_mldsa65_verify_message_cached_shared" "vg_mldsa65_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa65 .encoded).all (fun i => !isa.writesSp i) = true :=
  message_spSafe v V _ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) .encoded

theorem verifyMessage87_stub : stubCalleeG (Impl.MlDsa.X86_64.Message.verifyMessageCached (.ofVerify vstub) "s" (Impl.MlDsa.X86_64.Verify.verify vstub Spec.MlDsa.mlDsa87) Spec.MlDsa.mlDsa87 .encoded) VecLevel.sse.level stubStack 240 = true := by decide +kernel

/-- `(Spec.MlDsa.verifyMessageCachedApi Spec.MlDsa.mlDsa87 "mldsa87" "ML-DSA-87")`'s function as emitted over `v` meets its contract in constant time
and returns without secret residue. -/
theorem verifyMessage87_scrubbed (v : ArithImpl) (V : Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.verifyMessage "vg_mldsa87_verify_message_cached_shared" "vg_mldsa87_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa87 .encoded)
      ((Spec.MlDsa.verifyMessageCachedApi Spec.MlDsa.mlDsa87 "mldsa87" "ML-DSA-87").contract (X86_64.abi.withFns (Impl.MlDsa.X86_64.Verify.slotNames (primsWith v.code V.callee) Spec.MlDsa.mlDsa87)) 400) 32 :=
  verifyMessage_scrubbed v V _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    (calleeSide_of_fillG (by have hb := FnScrub.verifyBody87_fill v V; have hm := muHash_fill v V (Impl.MlDsa.verifyWords Spec.MlDsa.mlDsa87 .encoded); unfold messageR Impl.MlDsa.X86_64.Message.verifyMessageCached Impl.MlDsa.X86_64.callFlag; fill_gen) (Nat.zero_le _) verifyMessage87_stub)

theorem verifyMessage87_spSafe (v : ArithImpl) (V : Variant) : (Impl.MlDsa.X86_64.Fn.verifyMessage "vg_mldsa87_verify_message_cached_shared" "vg_mldsa87_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa87 .encoded).all (fun i => !isa.writesSp i) = true :=
  message_spSafe v V _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) .encoded

theorem matrixVerifyMessage44_stub : stubCalleeG (Impl.MlDsa.X86_64.Message.verifyMessageCached (.ofVerify vstub) "s" (Impl.MlDsa.X86_64.Verify.verify vstub Spec.MlDsa.mlDsa44) Spec.MlDsa.mlDsa44 .matrix) VecLevel.sse.level stubStack 240 = true := by decide +kernel

/-- `Spec.MlDsa.matrixVerifyMessage44Api`'s function as emitted over `v` meets its contract in constant time
and returns without secret residue. -/
theorem matrixVerifyMessage44_scrubbed (v : ArithImpl) (V : Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.verifyMessage "vg_mldsa44_verify_message_prepared_matrix_shared" "vg_mldsa44_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa44 .matrix)
      (Spec.MlDsa.matrixVerifyMessage44Api.contract (X86_64.abi.withFns (Impl.MlDsa.X86_64.Verify.slotNames (primsWith v.code V.callee) Spec.MlDsa.mlDsa44)) 400) 32 :=
  matrixVerifyMessage_scrubbed v V _ _ (List.mem_cons_self ..)
    (calleeSide_of_fillG (by have hb := FnScrub.verifyBody44_fill v V; have hm := muHash_fill v V (Impl.MlDsa.verifyWords Spec.MlDsa.mlDsa44 .matrix); unfold messageR Impl.MlDsa.X86_64.Message.verifyMessageCached Impl.MlDsa.X86_64.callFlag; fill_gen) (Nat.zero_le _) matrixVerifyMessage44_stub)

theorem matrixVerifyMessage44_spSafe (v : ArithImpl) (V : Variant) : (Impl.MlDsa.X86_64.Fn.verifyMessage "vg_mldsa44_verify_message_prepared_matrix_shared" "vg_mldsa44_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa44 .matrix).all (fun i => !isa.writesSp i) = true :=
  message_spSafe v V _ _ (List.mem_cons_self ..) .matrix

theorem matrixVerifyMessage65_stub : stubCalleeG (Impl.MlDsa.X86_64.Message.verifyMessageCached (.ofVerify vstub) "s" (Impl.MlDsa.X86_64.Verify.verify vstub Spec.MlDsa.mlDsa65) Spec.MlDsa.mlDsa65 .matrix) VecLevel.sse.level stubStack 240 = true := by decide +kernel

/-- `Spec.MlDsa.matrixVerifyMessage65Api`'s function as emitted over `v` meets its contract in constant time
and returns without secret residue. -/
theorem matrixVerifyMessage65_scrubbed (v : ArithImpl) (V : Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.verifyMessage "vg_mldsa65_verify_message_prepared_matrix_shared" "vg_mldsa65_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa65 .matrix)
      (Spec.MlDsa.matrixVerifyMessage65Api.contract (X86_64.abi.withFns (Impl.MlDsa.X86_64.Verify.slotNames (primsWith v.code V.callee) Spec.MlDsa.mlDsa65)) 400) 32 :=
  matrixVerifyMessage_scrubbed v V _ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (calleeSide_of_fillG (by have hb := FnScrub.verifyBody65_fill v V; have hm := muHash_fill v V (Impl.MlDsa.verifyWords Spec.MlDsa.mlDsa65 .matrix); unfold messageR Impl.MlDsa.X86_64.Message.verifyMessageCached Impl.MlDsa.X86_64.callFlag; fill_gen) (Nat.zero_le _) matrixVerifyMessage65_stub)

theorem matrixVerifyMessage65_spSafe (v : ArithImpl) (V : Variant) : (Impl.MlDsa.X86_64.Fn.verifyMessage "vg_mldsa65_verify_message_prepared_matrix_shared" "vg_mldsa65_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa65 .matrix).all (fun i => !isa.writesSp i) = true :=
  message_spSafe v V _ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) .matrix

theorem matrixVerifyMessage87_stub : stubCalleeG (Impl.MlDsa.X86_64.Message.verifyMessageCached (.ofVerify vstub) "s" (Impl.MlDsa.X86_64.Verify.verify vstub Spec.MlDsa.mlDsa87) Spec.MlDsa.mlDsa87 .matrix) VecLevel.sse.level stubStack 240 = true := by decide +kernel

/-- `Spec.MlDsa.matrixVerifyMessage87Api`'s function as emitted over `v` meets its contract in constant time
and returns without secret residue. -/
theorem matrixVerifyMessage87_scrubbed (v : ArithImpl) (V : Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.verifyMessage "vg_mldsa87_verify_message_prepared_matrix_shared" "vg_mldsa87_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa87 .matrix)
      (Spec.MlDsa.matrixVerifyMessage87Api.contract (X86_64.abi.withFns (Impl.MlDsa.X86_64.Verify.slotNames (primsWith v.code V.callee) Spec.MlDsa.mlDsa87)) 400) 32 :=
  matrixVerifyMessage_scrubbed v V _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    (calleeSide_of_fillG (by have hb := FnScrub.verifyBody87_fill v V; have hm := muHash_fill v V (Impl.MlDsa.verifyWords Spec.MlDsa.mlDsa87 .matrix); unfold messageR Impl.MlDsa.X86_64.Message.verifyMessageCached Impl.MlDsa.X86_64.callFlag; fill_gen) (Nat.zero_le _) matrixVerifyMessage87_stub)

theorem matrixVerifyMessage87_spSafe (v : ArithImpl) (V : Variant) : (Impl.MlDsa.X86_64.Fn.verifyMessage "vg_mldsa87_verify_message_prepared_matrix_shared" "vg_mldsa87_verify_with_cache_shared" (vlevel v V) (primsWith v.code V.callee) Spec.MlDsa.mlDsa87 .matrix).all (fun i => !isa.writesSp i) = true :=
  message_spSafe v V _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) .matrix

end VG.Proof.MlDsa.X86_64.VerifyScrub
