module

public import VerifiedGarbage.Proof.MlDsa.X86_64.FnScrub
public import VerifiedGarbage.Proof.MlDsa.X86_64.KeyGen.Inst
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Impl.MlDsa.X86_64.KeyGen.Inst
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Backend
public import VerifiedGarbage.Proof.MlDsa.X86_64.KeyGen.Call
public import VerifiedGarbage.TCB.X86_64.Target
import VerifiedGarbage.Proof.MlKem.X86_64.YLanes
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
public import VerifiedGarbage.Proof.MlDsa.X86_64.Message.Forward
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
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubFns
import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.Lit
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.X86_64.ScrubCall
import VerifiedGarbage.Proof.Framework.X86_64.GoFramed
import VerifiedGarbage.Proof.Framework.X86_64.GoForward
import VerifiedGarbage.Proof.Framework.X86_64.AbiGap

/-!
# ML-DSA's signing on x86-64, without secret residue

Each function as emitted (`Impl.MlDsa.X86_64.Fn`), over any implementation of
the polynomial arithmetic (`ArithImpl`), with its whole stack wiped by its
cleanup at the implementation's level: its code over the stub, but for the
call of the signing over the implementation, which is that over the stub with
the implementation's functions (`FnScrub`).
-/

-- separate module: the kernel's evaluation of the cleanup's side conditions, which a registration file may not hold

@[expose] public section

/-- The name of the signing that every entry point of a parameter set calls. -/
def VG.Proof.MlDsa.signWithCacheName (module : String) : String := s!"vg_{module}_sign_with_cache"

namespace VG.Proof.MlDsa.X86_64.SignScrub

open VG.X86_64 VG.X86_64.Scrub VG.Impl.Scrub.X86_64
open VG.Proof.MlDsa.X86_64 (ArithImpl)
open VG.Impl.MlDsa (KeyForm)
open VG.Proof.MlDsa.X86_64.FnScrub (stub stubStack)
open VG.Proof.MlDsa.X86_64.Sign (primsWith primsE)
open VG.Proof.MlDsa.X86_64.FnScrub (keccak_sides vlevel)
open VG.Proof.Sha3.X86_64.Scrub (Variant)
open Impl.Sha3.X86_64.Stream (Callee absorbWith padWith squeezeWith)

/-! ## The body every variant shares

The body calls the polynomial arithmetic by the addresses its variant's entry
stores (`Impl.MlDsa.X86_64.Fn.signShared`): it is its code over the stub
with the implementation's functions as the candidates of its indirect calls
(`fillI`), which the kernel checks once for each parameter set
(`body44_eq`), so the cleanup's side conditions of it follow from those of
the stub's code, which the kernel evaluates once (`stub44_ins`,
`stub44_inames`), and of the implementation's functions (`ArithImpl.sides`). -/

/-- What the cleanup needs of an instruction: a vector instruction of at most
the level `k`, and no load of MXCSR. -/
abbrev Ins (k : Nat) : Instr → Bool := fun i => (decide (i.vecLevelR ≤ k) && !loadsMxcsr i) && !Taint.clobbers i .rbp

/-- The functions the body over `B` and the sponge's functions over `K` calls
by their addresses, by the names the body over the stub calls them by, with
the names it calls them by. -/
def tableV (B : Impl.MlDsa.X86_64.Arith.Backend) (K : Callee) (ℓ : Nat) : List (String × String × Prog isa) :=
  (Impl.MlDsa.X86_64.Sign.slotNames (primsE true) ℓ).zip
    ((Impl.MlDsa.X86_64.Sign.slotNames (primsWith B true K) ℓ).zip
      [B.nttFrom, B.invNtt, (primsWith B true K).dot ℓ, B.rej8,
        ((primsWith B true K).orAhead ℓ (Impl.MlDsa.X86_64.Sign.maskName ℓ) ((primsWith B true K).mask ℓ)).2,
        B.highPack, B.lowBits, B.normLt, B.hintT0, B.addWin, B.bitUnpack, B.bitPack,
        absorbWith K, padWith K, squeezeWith K, ((primsWith B true K).ballFn ℓ).2, B.smallTable (if ℓ = 5 then 4 else 2), B.windows, B.zero.code])

/-- `tableV`, by the names the body over the stub calls its functions by. -/
def sigmaV (B : Impl.MlDsa.X86_64.Arith.Backend) (K : Callee) (ℓ : Nat) (f : String) : Option (String × Prog isa) :=
  (tableV B K ℓ).lookup f

theorem lookup_zip_isSome {β : Type} {n : String} :
    ∀ (l₁ : List String) (l₂ : List β), l₁.length ≤ l₂.length → n ∈ l₁ → (List.lookup n (l₁.zip l₂)).isSome
  | [], _, _, h => absurd h List.not_mem_nil
  | _ :: _, [], h, _ => absurd h (by simp)
  | a :: l₁, _ :: l₂, h, hn => by
    simp only [List.zip_cons_cons, List.lookup]
    split
    · rfl
    · rename_i hne
      rcases List.mem_cons.mp hn with rfl | hn
      · simp at hne
      · exact lookup_zip_isSome l₁ l₂ (by simpa using h) hn

theorem sigmaV_isSome (B : Impl.MlDsa.X86_64.Arith.Backend) (K : Callee) (ℓ : Nat) {n : String}
    (hn : n ∈ Impl.MlDsa.X86_64.Sign.slotNames (primsE true) ℓ) : (sigmaV B K ℓ n).isSome :=
  lookup_zip_isSome _ _ (by simp [Impl.MlDsa.X86_64.Sign.slotNames]) hn

theorem sigmaV_side (v : ArithImpl) (V : Variant) {ℓ : Nat} (hℓ : ℓ = 4 ∨ ℓ = 5 ∨ ℓ = 7) :
    ∀ f g d, sigmaV v.code V.callee ℓ f = some (g, d) →
      g ∈ Impl.MlDsa.X86_64.Sign.slotNames (primsWith v.code true V.callee) ℓ ∧
        calleeSide d (vlevel v V).level 24 = true := by
  intro f g d h
  have hm := FnScrub.mem_of_lookup h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, -⟩ := v.sides
  have h7' : calleeSide ((primsWith v.code true V.callee).orAhead ℓ (Impl.MlDsa.X86_64.Sign.maskName ℓ)
      ((primsWith v.code true V.callee).mask ℓ)).2 v.level.level 24 = true := by
    unfold Impl.MlDsa.X86_64.Sign.Prims.orAhead
    split
    · exact v.sides.ahead _ _ (by assumption)
    · unfold Impl.MlDsa.X86_64.Sign.Prims.mask
      split
      exacts [v.sides.expandMask8, v.sides.expandMask4]
  obtain ⟨ka, kp, ks⟩ := keccak_sides V
  have kb : calleeSide ((primsWith v.code true V.callee).ballFn ℓ).2 V.callee.vec.level 24 = true :=
    Proof.MlDsa.X86_64.Sign.ballFn_cases v.code true V.callee ℓ (m := fun _ c => calleeSide c V.callee.vec.level 24 = true)
      (FnScrub.ballOfState_side V) (FnScrub.ball_side V)
  have hw := v.sides.windows
  have hz := v.sides.zero
  have hf := v.sides.nttFrom
  have hl : v.level.level ≤ (vlevel v V).level := level_join_left _ _
  have hr : V.callee.vec.level ≤ (vlevel v V).level := level_join_right _ _
  obtain ⟨⟨_, _⟩, hm, rfl⟩ := List.mem_map.mp hm
  obtain ⟨hg, hd⟩ := List.of_mem_zip (List.of_mem_zip hm).2
  refine ⟨hg, ?_⟩
  clear hm hg h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact calleeSide_mono hr (Nat.le_refl _) (by with_reducible assumption)
    | exact calleeSide_mono hl (Nat.le_refl _) (by with_reducible assumption)
    | (refine calleeSide_mono hl (Nat.le_refl _) ?_
       rcases hℓ with rfl | rfl | rfl
       exacts [v.sides.dot4, v.sides.dot5, v.sides.dot7])
    | (refine calleeSide_mono hl (Nat.le_refl _) ?_
       rcases hℓ with rfl | rfl | rfl
       exacts [v.sides.smallTable2, v.sides.smallTable4, v.sides.smallTable2])

/-- What the cleanup needs of the body over `v` and `V`, from what it needs of its
code over the stub. -/
theorem body_side (v : ArithImpl) (V : Variant) {p : Spec.MlDsa.Params} (hℓ : p.ℓ = 4 ∨ p.ℓ = 5 ∨ p.ℓ = 7)
    (he : Impl.MlDsa.X86_64.Sign.sign (primsWith v.code true V.callee) p =
      fillI (sigmaV v.code V.callee p.ℓ) (Impl.MlDsa.X86_64.Sign.sign (primsE true) p))
    (hs : (Impl.MlDsa.X86_64.Sign.sign (primsE true) p).allInstrs (Ins VecLevel.sse.level) = true)
    (hn : (UpperLock.inames (Impl.MlDsa.X86_64.Sign.sign (primsE true) p)).all
      (fun n => decide (n ∈ Impl.MlDsa.X86_64.Sign.slotNames (primsE true) p.ℓ)) = true) :
    (Impl.MlDsa.X86_64.Sign.sign (primsWith v.code true V.callee) p).allInstrs (Ins (vlevel v V).level) = true ∧
      ∀ n ∈ UpperLock.inames (Impl.MlDsa.X86_64.Sign.sign (primsWith v.code true V.callee) p),
        n ∈ Impl.MlDsa.X86_64.Sign.slotNames (primsWith v.code true V.callee) p.ℓ := by
  have hsd : ∀ f g d, sigmaV v.code V.callee p.ℓ f = some (g, d) →
      d.allInstrs (Ins (vlevel v V).level) = true ∧ UpperLock.inames d = [] := fun f g d h => by
    have := (sigmaV_side v V hℓ f g d h).2
    simp only [calleeSide_eq, lvAll_eq, Bool.and_eq_true, List.isEmpty_iff] at this
    exact ⟨this.1.2, this.2⟩
  rw [he]
  refine ⟨fillI_allInstrs (fun f g d h => (hsd f g d h).1) _ (side_mono (Nat.zero_le _) hs),
    fillI_inames (fun f g d h => ⟨(sigmaV_side v V hℓ f g d h).1, (hsd f g d h).2⟩) _ fun n hn' => ?_⟩
  exact .inr (sigmaV_isSome _ _ _ (of_decide_eq_true (List.all_eq_true.mp hn n hn')))

theorem body44_eq (v : ArithImpl) (K : Callee) :
    Impl.MlDsa.X86_64.Sign.sign (primsWith v.code true K) Spec.MlDsa.mlDsa44 =
      fillI (sigmaV v.code K 4) (Impl.MlDsa.X86_64.Sign.sign (primsE true) Spec.MlDsa.mlDsa44) := by
  kernel_rfl

theorem stub44_ins : (Impl.MlDsa.X86_64.Sign.sign (primsE true) Spec.MlDsa.mlDsa44).allInstrs
    (Ins VecLevel.sse.level) = true := (by lit_decide : Sign.sign44V.allInstrs (Ins VecLevel.sse.level) = true)

theorem stub44_inames : (UpperLock.inames (Impl.MlDsa.X86_64.Sign.sign (primsE true) Spec.MlDsa.mlDsa44)).all
    (fun n => decide (n ∈ Impl.MlDsa.X86_64.Sign.slotNames (primsE true) 4)) = true :=
  (by lit_decide : (UpperLock.inames Sign.sign44V).all
    (fun n => decide (n ∈ Impl.MlDsa.X86_64.Sign.slotNames (primsE true) 4)) = true)

/-! ## Around the body -/

theorem fillSlots_ins {k a : Nat} : ∀ (o : Nat) (ns : List String),
    (Code.block (Impl.MlDsa.X86_64.Sign.fillSlots o ns ++
      ([.mov32 .r10 (.imm (BitVec.ofNat 32 a))] : List Instr)) : Prog isa).allInstrs (Ins k) = true
  | _, [] => rfl
  | o, _ :: ns => by
    have ih := fillSlots_ins (k := k) (a := a) (o + 8) ns
    simp only [Impl.MlDsa.X86_64.Sign.fillSlots, List.cons_append, Code.allInstrs] at ih ⊢
    rw [ih]; rfl

theorem shared_ins {k a : Nat} {ns : List String} {b : String} {c : Prog isa} (hc : c.allInstrs (Ins k) = true) :
    (Impl.MlDsa.X86_64.Sign.signVia a ns b c).allInstrs (Ins k) = true := by
  have hf := fillSlots_ins (k := k) (a := a) 0 ns
  simp only [Impl.MlDsa.X86_64.Sign.signVia, Code.allInstrs] at hf ⊢
  rw [hf, hc]; rfl

theorem shared_inames {a : Nat} {ns : List String} {b : String} {c : Prog isa} :
    UpperLock.inames (Impl.MlDsa.X86_64.Sign.signVia a ns b c) = UpperLock.inames c := by
  simp only [Impl.MlDsa.X86_64.Sign.signVia, UpperLock.inames, List.nil_append]

theorem callFlag_ins {k : Nat} {n : String} {c : Prog isa} (key : KeyForm) (hc : c.allInstrs (Ins k) = true) :
    (Impl.MlDsa.X86_64.callFlag .r9 key n c).allInstrs (Ins k) = true := by
  cases key
  · exact hc
  · simp only [Impl.MlDsa.X86_64.callFlag, Code.allInstrs, hc, Bool.true_and]; rfl

theorem callFlag_inames {n : String} {c : Prog isa} (key : KeyForm) :
    UpperLock.inames (Impl.MlDsa.X86_64.callFlag .r9 key n c) = UpperLock.inames c := by
  cases key <;> simp only [Impl.MlDsa.X86_64.callFlag, UpperLock.inames, List.nil_append, List.append_nil]

theorem callFlag_depth {n : String} {c : Prog isa} (key : KeyForm) :
    (Impl.MlDsa.X86_64.callFlag .r9 key n c).x86_64Depth = c.x86_64Depth + 8 := by
  cases key <;> simp only [Impl.MlDsa.X86_64.callFlag, Code.x86_64Depth, Nat.zero_max, Nat.max_zero]

theorem entry_ins {k : Nat} {n : String} {c : Prog isa} {key : KeyForm} {p : Spec.MlDsa.Params} (hc : c.allInstrs (Ins k) = true) :
    (Impl.MlDsa.X86_64.Sign.entry n c key p).allInstrs (Ins k) = true := by
  simp only [Impl.MlDsa.X86_64.Sign.entry, Code.allInstrs, callFlag_ins key hc, Bool.and_true]
  cases key <;> rfl

theorem entry_inames {n : String} {c : Prog isa} {key : KeyForm} {p : Spec.MlDsa.Params} :
    UpperLock.inames (Impl.MlDsa.X86_64.Sign.entry n c key p) = UpperLock.inames c := by
  simp only [Impl.MlDsa.X86_64.Sign.entry, UpperLock.inames, callFlag_inames, List.nil_append]

theorem entry_depth {n : String} {c : Prog isa} {key : KeyForm} {p : Spec.MlDsa.Params} :
    (Impl.MlDsa.X86_64.Sign.entry n c key p).x86_64Depth = c.x86_64Depth + 8 := by
  simp only [Impl.MlDsa.X86_64.Sign.entry, Code.x86_64Depth, callFlag_depth, Nat.zero_max]

/-- What the cleanup needs of the sponge functions `S`, at the level `k`. -/
def SpongeSide (S : Impl.MlDsa.X86_64.Message.Sponge) (k : Nat) : Prop :=
  calleeSide S.absorb k 24 = true ∧ calleeSide S.pad k 24 = true ∧ calleeSide S.squeeze k 24 = true

/-- The sponge functions of the signing over `v` and `V`, which its message
signing calls too. -/
abbrev spongeOf (v : ArithImpl) (V : Variant) : Impl.MlDsa.X86_64.Message.Sponge :=
  .ofPrims (primsWith v.code true V.callee)

theorem spongeOf_ok (v : ArithImpl) (V : Variant) : Proof.MlDsa.X86_64.Message.SpOk (spongeOf v V) :=
  Proof.MlKem.X86_64.SpongeOk.of_permutation V.toPermutation

theorem spongeOf_side (v : ArithImpl) (V : Variant) : SpongeSide (spongeOf v V) (vlevel v V).level :=
  have h := keccak_sides V
  have hr := level_join_right v.level V.callee.vec
  ⟨calleeSide_mono hr (Nat.le_refl _) h.1, calleeSide_mono hr (Nat.le_refl _) h.2.1,
    calleeSide_mono hr (Nat.le_refl _) h.2.2⟩

theorem side_parts {c : Prog isa} {k n : Nat} (h : calleeSide c k n = true) :
    c.allInstrs (Ins k) = true ∧ UpperLock.inames c = [] ∧ c.x86_64Depth ≤ n := by
  simp only [calleeSide_eq, lvAll_eq, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
  exact ⟨h.1.2, h.2, h.1.1⟩

theorem argMov_ins {k : Nat} (d : Reg) (hd : d ∈ Impl.MlDsa.X86_64.Message.argRegs6) (a : Impl.MlDsa.X86_64.Message.Arg) :
    (Code.block (a.mov d) : Prog isa).allInstrs (Ins k) = true := by
  simp only [Impl.MlDsa.X86_64.Message.argRegs6, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> cases a <;> rfl

theorem setArgs_ins {k : Nat} (as : List Impl.MlDsa.X86_64.Message.Arg) :
    (Code.block (Impl.MlDsa.X86_64.Message.setArgs as) : Prog isa).allInstrs (Ins k) = true := by
  rw [Code.allInstrs_eq, List.all_eq_true]
  intro i hi
  simp only [instrs, Impl.MlDsa.X86_64.Message.setArgs, List.mem_flatMap] at hi
  obtain ⟨⟨d, a⟩, hm, hi⟩ := hi
  have := argMov_ins (k := k) d (List.of_mem_zip hm).1 a
  rw [Code.allInstrs_eq, List.all_eq_true] at this
  exact this i (by simpa [instrs] using hi)

theorem zeroize_inames : UpperLock.inames (Impl.Zeroize.X86_64.zeroize : Prog isa) = [] := by decide

theorem zeroize_depth : (Impl.Zeroize.X86_64.zeroize : Prog isa).x86_64Depth ≤ 24 := by decide

theorem signMessage_ins {S : Impl.MlDsa.X86_64.Message.Sponge} {k : Nat} (hS : SpongeSide S k) {n : String} {c : Prog isa} {p : Spec.MlDsa.Params}
    (key : KeyForm) (hc : c.allInstrs (Ins k) = true) :
    (Impl.MlDsa.X86_64.Message.signMessage S n c p key).allInstrs (Ins k) = true := by
  have ha := (side_parts hS.1).1
  have hp' := (side_parts hS.2.1).1
  have hs := (side_parts hS.2.2).1
  have hsa : ∀ as, (Code.block (Impl.MlDsa.X86_64.Message.setArgs as) : Prog isa).allInstrs (Ins k) = true :=
    setArgs_ins
  have hmv : ∀ a : Impl.MlDsa.X86_64.Message.Arg, (Code.block (a.mov .rdi) : Prog isa).allInstrs (Ins k) = true :=
    fun a => argMov_ins .rdi (by decide) a
  simp only [Impl.MlDsa.X86_64.Message.signMessage, Impl.MlDsa.X86_64.Message.top,
    Impl.MlDsa.X86_64.Message.muHash, Impl.MlDsa.X86_64.Message.zeroSt, Impl.MlDsa.X86_64.Message.kabs,
    Impl.MlDsa.X86_64.Message.kpad, Impl.MlDsa.X86_64.Message.ksqz, Impl.MlDsa.X86_64.Message.callA, Impl.MlDsa.X86_64.Message.callK,
    Impl.MlDsa.X86_64.Message.wipeE,
    Code.allInstrs] at hsa hmv ⊢
  simp only [callFlag_ins key hc, ha, hp', hs, hsa, hmv, Bool.and_true, Bool.true_and]
  cases key <;> rfl

theorem signMessage_inames {S : Impl.MlDsa.X86_64.Message.Sponge} {k : Nat} (hS : SpongeSide S k) {n : String} {c : Prog isa} {p : Spec.MlDsa.Params} {key : KeyForm} :
    UpperLock.inames (Impl.MlDsa.X86_64.Message.signMessage S n c p key) = UpperLock.inames c := by
  simp only [Impl.MlDsa.X86_64.Message.signMessage, Impl.MlDsa.X86_64.Message.top,
    Impl.MlDsa.X86_64.Message.muHash, Impl.MlDsa.X86_64.Message.zeroSt, Impl.MlDsa.X86_64.Message.kabs,
    Impl.MlDsa.X86_64.Message.kpad, Impl.MlDsa.X86_64.Message.ksqz, Impl.MlDsa.X86_64.Message.callA, Impl.MlDsa.X86_64.Message.callK,
    Impl.MlDsa.X86_64.Message.wipeE,
    UpperLock.inames, callFlag_inames, zeroize_inames, (side_parts hS.1).2.1, (side_parts hS.2.1).2.1, (side_parts hS.2.2).2.1, List.nil_append, List.append_nil]

theorem signMessage_depth {S : Impl.MlDsa.X86_64.Message.Sponge} {k : Nat} (hS : SpongeSide S k) {n : String} {c : Prog isa} {p : Spec.MlDsa.Params} {key : KeyForm}
    (hc : c.x86_64Depth ≤ 192) : (Impl.MlDsa.X86_64.Message.signMessage S n c p key).x86_64Depth ≤ 272 := by
  simp only [Impl.MlDsa.X86_64.Message.signMessage, Impl.MlDsa.X86_64.Message.top,
    Impl.MlDsa.X86_64.Message.muHash, Impl.MlDsa.X86_64.Message.zeroSt, Impl.MlDsa.X86_64.Message.kabs,
    Impl.MlDsa.X86_64.Message.kpad, Impl.MlDsa.X86_64.Message.ksqz, Impl.MlDsa.X86_64.Message.callA, Impl.MlDsa.X86_64.Message.callK,
    Impl.MlDsa.X86_64.Message.wipeE,
    Impl.MlDsa.X86_64.Message.signRegs, Code.x86_64Depth, callFlag_depth, Instr.frameBytes,
    List.length_cons, List.length_nil, Nat.zero_max, Nat.max_zero]
  have := (side_parts hS.1).2.2; have := (side_parts hS.2.1).2.2; have := (side_parts hS.2.2).2.2
  have := zeroize_depth
  refine Nat.le_trans (Nat.add_le_add_right (m := 200) ?_ _) (by decide)
  simp only [Nat.max_le]
  omega

/-! ## The hedged message signing, a call of the shared code -/

theorem forward_ins {k : Nat} {d : String} {c : Prog isa} (hc : c.allInstrs (Ins k) = true) :
    (Impl.ForwardCall.X86_64.forwardG 24 16 2 d c).allInstrs (Ins k) = true := by
  simp only [Impl.ForwardCall.X86_64.forwardG, Code.allInstrs, hc, Bool.and_true]
  rfl

theorem forward_inames {d : String} {c : Prog isa} :
    UpperLock.inames (Impl.ForwardCall.X86_64.forwardG 24 16 2 d c) = UpperLock.inames c := by
  simp only [Impl.ForwardCall.X86_64.forwardG, UpperLock.inames, List.nil_append]

theorem forward_depth {d : String} {c : Prog isa} (hc : c.x86_64Depth ≤ 272) :
    (Impl.ForwardCall.X86_64.forwardG 24 16 2 d c).x86_64Depth ≤ 304 := by
  simp only [Impl.ForwardCall.X86_64.forwardG, Code.x86_64Depth, Instr.frameBytes, Nat.zero_max]
  exact Nat.add_le_add_right (Nat.add_le_add_right hc 8) 24

/-- What the cleanup needs of the entry of `v`'s variant of ML-DSA-44's signing, which calls the body `b`. -/
theorem shared44 (v : ArithImpl) (V : Variant) (b : String) :
    (Impl.MlDsa.X86_64.Fn.signShared b (primsWith v.code true V.callee) Spec.MlDsa.mlDsa44).allInstrs (Ins (vlevel v V).level) = true ∧
      ∀ n ∈ UpperLock.inames (Impl.MlDsa.X86_64.Fn.signShared b (primsWith v.code true V.callee) Spec.MlDsa.mlDsa44),
        n ∈ Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa44 := by
  obtain ⟨h1, h2⟩ := body_side v V (p := Spec.MlDsa.mlDsa44) (by decide) (body44_eq v V.callee) stub44_ins stub44_inames
  exact ⟨shared_ins h1, by rw [Impl.MlDsa.X86_64.Fn.signShared, shared_inames]; exact h2⟩

theorem shared44_sp (v : ArithImpl) (V : Variant) (b : String) :
    (Impl.MlDsa.X86_64.Fn.signShared b (primsWith v.code true V.callee) Spec.MlDsa.mlDsa44).all (fun i => !isa.writesSp i) = true :=
  Proof.MlDsa.X86_64.Message.signVia_spSafe (Proof.MlDsa.X86_64.Sign.sign_spSafe v V.toPermutation (.inl rfl))

/-- `sign44_scrubbed`, with what it leaves in `scratch`. -/
theorem sign44_scrubbedK (v : ArithImpl) (V : Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.signEntry (vlevel v V) (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa44 .encoded)
      (Proof.MlDsa.Sign.signContractK Spec.MlDsa.mlDsa44 (Proof.MlDsa.X86_64.Sign.keepNX Spec.MlDsa.mlDsa44) (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa44)) 216) 32 := by
  have hsat : ∃ s, (Proof.MlDsa.Sign.signContractK Spec.MlDsa.mlDsa44 (Proof.MlDsa.X86_64.Sign.keepNX Spec.MlDsa.mlDsa44) X86_64.abi 216).pre s :=
    let ⟨s, hs⟩ := VG.Proof.MlDsa.X86_64.Sign.sign_sat16 (.inl rfl); ⟨s, hs⟩
  have hs := shared44 v V (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body")
  obtain ⟨hlv, hmx, hfp⟩ := allInstrs_level (Nat.le_refl _) (entry_ins (n := (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx)) (key := .encoded) hs.1)
  exact goVerifiedScrubbedAllFns (vlevel v V) (Proof.MlDsa.X86_64.Message.signEntryV_verifiedK v V.toPermutation (List.mem_cons_self ..) _ _)
    (PostOut.withFns (VG.Proof.MlDsa.X86_64.Scrub.signOutK Spec.MlDsa.mlDsa44 _ _)) (Proof.MlDsa.X86_64.Message.signEntry_spSafe (shared44_sp v V (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body")) .encoded)
    (by rw [entry_depth]; have : Code.x86_64Depth (Impl.MlDsa.X86_64.Fn.signShared (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa44) ≤ 192 := (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_self ..) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body")).depth; omega_using [this]) hlv (mxSame_of_noLoad hmx) (by rw [entry_inames]; exact hs.2) hfp
      hsat (by decide) (by decide)

/-- `Spec.MlDsa.sign44Api`'s function as emitted over `v` meets its contract in constant time
and returns without secret residue. -/
theorem sign44_scrubbed (v : ArithImpl) (V : Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.signEntry (vlevel v V) (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa44 .encoded)
      ((Spec.MlDsa.sign44Api).contract (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa44)) 216) 32 :=
  (sign44_scrubbedK v V).post_mono id fun _ _ _ _ _ _ _ _ h => h.1

/-- What `Spec.MlDsa.sign44Api`'s function as emitted over `v` leaves in `scratch` is public. -/
theorem sign44_public (v : ArithImpl) (V : Variant) :
    (Spec.MlDsa.signScratchOut Spec.MlDsa.mlDsa44).Of (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa44))
      (Impl.MlDsa.X86_64.Fn.signEntry (vlevel v V) (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa44 .encoded)
      ((Spec.MlDsa.sign44Api).contract (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa44)) 216) :=
  Proof.MlDsa.Sign.sign_public (sign44_scrubbedK v V).verified

theorem sign44_spSafe (v : ArithImpl) (V : Variant) :
    (Impl.MlDsa.X86_64.Fn.signEntry (vlevel v V) (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa44 .encoded).all
      (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe <| scrubKs_spSafe (Proof.MlDsa.X86_64.Message.signEntry_spSafe (shared44_sp v V (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body")) .encoded)

/-- `matrixSign44_scrubbed`, with what it leaves in `scratch`. -/
theorem matrixSign44_scrubbedK (v : ArithImpl) (V : Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.signEntry (vlevel v V) (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa44 .matrix)
      (Proof.MlDsa.Sign.matrixSignContractK Spec.MlDsa.mlDsa44 (Proof.MlDsa.X86_64.Sign.keepNXM Spec.MlDsa.mlDsa44) (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa44)) 216) 32 := by
  have hsat : ∃ s, (Proof.MlDsa.Sign.matrixSignContractK Spec.MlDsa.mlDsa44 (Proof.MlDsa.X86_64.Sign.keepNXM Spec.MlDsa.mlDsa44) X86_64.abi 216).pre s :=
    let ⟨s, hs⟩ := VG.Proof.MlDsa.X86_64.Sign.matrixSign_sat16 (.inl rfl); ⟨s, hs⟩
  have hs := shared44 v V (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body")
  obtain ⟨hlv, hmx, hfp⟩ := allInstrs_level (Nat.le_refl _) (entry_ins (n := (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx)) (key := .matrix) hs.1)
  exact goVerifiedScrubbedAllFns (vlevel v V) (Proof.MlDsa.X86_64.Message.signMatrixEntryV_verifiedK v V.toPermutation (List.mem_cons_self ..) _ _)
    (PostOut.withFns (VG.Proof.MlDsa.X86_64.Scrub.matrixSignOutK Spec.MlDsa.mlDsa44 _ _)) (Proof.MlDsa.X86_64.Message.signEntry_spSafe (shared44_sp v V (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body")) .matrix)
    (by rw [entry_depth]; have : Code.x86_64Depth (Impl.MlDsa.X86_64.Fn.signShared (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa44) ≤ 192 := (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_self ..) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body")).depth; omega_using [this]) hlv (mxSame_of_noLoad hmx) (by rw [entry_inames]; exact hs.2) hfp
      hsat (by decide) (by decide)

/-- `Spec.MlDsa.matrixSign44Api`'s function as emitted over `v` meets its contract in constant time
and returns without secret residue. -/
theorem matrixSign44_scrubbed (v : ArithImpl) (V : Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.signEntry (vlevel v V) (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa44 .matrix)
      ((Spec.MlDsa.matrixSign44Api).contract (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa44)) 216) 32 :=
  (matrixSign44_scrubbedK v V).post_mono id fun _ _ _ _ _ _ _ _ h => h.1

/-- What `Spec.MlDsa.matrixSign44Api`'s function as emitted over `v` leaves in `scratch` is public. -/
theorem matrixSign44_public (v : ArithImpl) (V : Variant) :
    (Spec.MlDsa.matrixSignScratchOut Spec.MlDsa.mlDsa44).Of (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa44))
      (Impl.MlDsa.X86_64.Fn.signEntry (vlevel v V) (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa44 .matrix)
      ((Spec.MlDsa.matrixSign44Api).contract (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa44)) 216) :=
  Proof.MlDsa.Sign.matrixSign_public (matrixSign44_scrubbedK v V).verified

theorem matrixSign44_spSafe (v : ArithImpl) (V : Variant) :
    (Impl.MlDsa.X86_64.Fn.signEntry (vlevel v V) (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa44 .matrix).all
      (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe <| scrubKs_spSafe (Proof.MlDsa.X86_64.Message.signEntry_spSafe (shared44_sp v V (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body")) .matrix)

/-- `signMessage44_scrubbed`, with what it leaves in `scratch`. -/
theorem signMessage44_scrubbedK (v : ArithImpl) (V : Variant) (d : String) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa44 .encoded)
      (Proof.MlDsa.Sign.signMessageContractK Spec.MlDsa.mlDsa44 (Proof.MlDsa.X86_64.Message.keepMsg Spec.MlDsa.mlDsa44 .encoded 0) (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa44)) 320) 32 := by
  have hs := shared44 v V (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body")
  obtain ⟨hlv, hmx, hfp⟩ := allInstrs_level (Nat.le_refl _) (forward_ins (d := d) (signMessage_ins (spongeOf_side v V) (n := (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx)) .encoded hs.1))
  have hsp := Proof.MlDsa.X86_64.Message.signMessage_spSafe (spongeOf_ok v V) (shared44_sp v V (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body")) .encoded (p := Spec.MlDsa.mlDsa44) (n := (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx))
  have hd := signMessage_depth (spongeOf_side v V) (n := (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx)) (p := Spec.MlDsa.mlDsa44) (key := .encoded) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_self ..) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body")).depth
  have hin : ∀ n ∈ UpperLock.inames (Impl.ForwardCall.X86_64.forwardG 24 16 2 d (Impl.MlDsa.X86_64.Message.signMessage (.ofPrims (primsWith v.code true V.callee)) (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Impl.MlDsa.X86_64.Fn.signShared (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa44) Spec.MlDsa.mlDsa44 .encoded)),
      n ∈ Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa44 := by
    rw [forward_inames, signMessage_inames (spongeOf_side v V)]; exact hs.2
  have hb := verifiedScrubbedAllA (lm := Impl.MlDsa.X86_64.Fn.signLm Spec.MlDsa.mlDsa44 (vlevel v V) .encoded) (rb := 32)
    (scrubAbiCore_abiG_fns 16 _ _) (vlevel v V)
    (Proof.MlDsa.X86_64.Message.signMessageFwd_verifiedFGK (spongeOf_ok v V) (d := d) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_self ..) _) (List.mem_cons_self ..) hsp hd)
    (VG.Proof.MlDsa.X86_64.Scrub.signMessageOutGK Spec.MlDsa.mlDsa44 _ _ _) (VG.X86_64.forward_spSafeG hsp)
    (forward_depth hd) hlv (mxSame_of_noLoad hmx) (fun _ _ hp n hn => (Abi.pub_withFns_iff.mp hp).2 n (hin n hn)) hfp rfl
  have ho := VG.Proof.MlDsa.X86_64.Scrub.signMessageOutGK Spec.MlDsa.mlDsa44 304 (Proof.MlDsa.X86_64.Message.keepMsg Spec.MlDsa.mlDsa44 .encoded 0) (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa44)
  have hsat : ∃ s, (Proof.MlDsa.Sign.signMessageContractK Spec.MlDsa.mlDsa44 (Proof.MlDsa.X86_64.Message.keepMsg Spec.MlDsa.mlDsa44 .encoded 0) (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa44)) 320).pre s :=
    (Proof.MlDsa.X86_64.Message.signMessage_sat320 (p := Spec.MlDsa.mlDsa44) (List.mem_cons_self ..)).imp fun _ h => h
  show VerifiedScrubbed target _ (Proof.MlDsa.Sign.signMessageContractK Spec.MlDsa.mlDsa44 (Proof.MlDsa.X86_64.Message.keepMsg Spec.MlDsa.mlDsa44 .encoded 0) (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa44)) 320) 32
  rw [show Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa44 = _ :: _ from rfl] at hb ho hsat hin ⊢
  unfold Proof.MlDsa.Sign.signMessageContractK at ho
  simp only [abiG_withFns_ptrBits] at hb ho
  try rw [abiG_withFns_ptrBits'] at hb
  try rw [abiG_withFns_ptrBits'] at ho
  unfold Proof.MlDsa.Sign.signMessageContractK at hsat ⊢
  simp only [abi_withFns_ptrBits] at hsat ⊢
  try rw [abi_withFns_ptrBits'] at hsat
  try rw [abi_withFns_ptrBits']
  exact goFramed_scrubKsSP (goPair_fnsG (Nat.le_of_ble_eq_true rfl)) hb ho (VG.X86_64.forward_spSafeG hsp)
    (forward_depth hd) (Nat.le_refl _) (fun _ _ hp n hn => VG.X86_64.Scrub.fns_pub hp n (hin n hn)) hsat (by decide)

/-- `Spec.MlDsa.signMessage44Api`'s function as emitted over `v` meets its contract in constant time
and returns without secret residue. -/
theorem signMessage44_scrubbed (v : ArithImpl) (V : Variant) (d : String) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa44 .encoded)
      ((Spec.MlDsa.signMessage44Api).contract (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa44)) 320) 32 :=
  (signMessage44_scrubbedK v V d).post_mono id fun _ _ _ _ _ _ _ _ _ _ _ h => h.1

/-- What `Spec.MlDsa.signMessage44Api`'s function as emitted over `v` leaves in `scratch` is public. -/
theorem signMessage44_public (v : ArithImpl) (V : Variant) (d : String) :
    (Spec.MlDsa.signMessageScratchOut Spec.MlDsa.mlDsa44).Of (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa44))
      (Impl.MlDsa.X86_64.Fn.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa44 .encoded)
      ((Spec.MlDsa.signMessage44Api).contract (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa44)) 320) :=
  Proof.MlDsa.Sign.signMessage_public (signMessage44_scrubbedK v V d).verified

theorem signMessage44_spSafe (v : ArithImpl) (V : Variant) (d : String) :
    (Impl.MlDsa.X86_64.Fn.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa44 .encoded).all
      (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe (scrubKs_spSafe (VG.X86_64.forward_spSafeG (Proof.MlDsa.X86_64.Message.signMessage_spSafe (spongeOf_ok v V) (shared44_sp v V (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body")) .encoded)))

/-- `matrixSignMessage44_scrubbed`, with what it leaves in `scratch`. -/
theorem matrixSignMessage44_scrubbedK (v : ArithImpl) (V : Variant) (d : String) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa44 .matrix)
      (Proof.MlDsa.Sign.matrixSignMessageContractK Spec.MlDsa.mlDsa44 (Proof.MlDsa.X86_64.Message.keepMsg Spec.MlDsa.mlDsa44 .matrix) (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa44)) 320) 32 := by
  have hs := shared44 v V (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body")
  obtain ⟨hlv, hmx, hfp⟩ := allInstrs_level (Nat.le_refl _) (forward_ins (d := d) (signMessage_ins (spongeOf_side v V) (n := (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx)) .matrix hs.1))
  have hsp := Proof.MlDsa.X86_64.Message.signMessage_spSafe (spongeOf_ok v V) (shared44_sp v V (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body")) .matrix (p := Spec.MlDsa.mlDsa44) (n := (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx))
  have hd := signMessage_depth (spongeOf_side v V) (n := (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx)) (p := Spec.MlDsa.mlDsa44) (key := .matrix) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_self ..) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body")).depth
  have hin : ∀ n ∈ UpperLock.inames (Impl.ForwardCall.X86_64.forwardG 24 16 2 d (Impl.MlDsa.X86_64.Message.signMessage (.ofPrims (primsWith v.code true V.callee)) (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Impl.MlDsa.X86_64.Fn.signShared (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa44) Spec.MlDsa.mlDsa44 .matrix)),
      n ∈ Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa44 := by
    rw [forward_inames, signMessage_inames (spongeOf_side v V)]; exact hs.2
  have hb := verifiedScrubbedAllA (lm := Impl.MlDsa.X86_64.Fn.signLm Spec.MlDsa.mlDsa44 (vlevel v V) .matrix) (rb := 32)
    (scrubAbiCore_abiG_fns 16 _ _) (vlevel v V)
    (Proof.MlDsa.X86_64.Message.signMessageMatrixFwd_verifiedFGK (spongeOf_ok v V) (d := d) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_self ..) _) (List.mem_cons_self ..) hsp hd)
    (VG.Proof.MlDsa.X86_64.Scrub.matrixSignMessageOutGK Spec.MlDsa.mlDsa44 _ _ _) (VG.X86_64.forward_spSafeG hsp)
    (forward_depth hd) hlv (mxSame_of_noLoad hmx) (fun _ _ hp n hn => (Abi.pub_withFns_iff.mp hp).2 n (hin n hn)) hfp rfl
  have ho := VG.Proof.MlDsa.X86_64.Scrub.matrixSignMessageOutGK Spec.MlDsa.mlDsa44 304 (Proof.MlDsa.X86_64.Message.keepMsg Spec.MlDsa.mlDsa44 .matrix) (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa44)
  have hsat : ∃ s, (Proof.MlDsa.Sign.matrixSignMessageContractK Spec.MlDsa.mlDsa44 (Proof.MlDsa.X86_64.Message.keepMsg Spec.MlDsa.mlDsa44 .matrix) (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa44)) 320).pre s :=
    (Proof.MlDsa.X86_64.Message.signMessageMatrix_sat320 (p := Spec.MlDsa.mlDsa44) (List.mem_cons_self ..)).imp fun _ h => h
  show VerifiedScrubbed target _ (Proof.MlDsa.Sign.matrixSignMessageContractK Spec.MlDsa.mlDsa44 (Proof.MlDsa.X86_64.Message.keepMsg Spec.MlDsa.mlDsa44 .matrix) (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa44)) 320) 32
  rw [show Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa44 = _ :: _ from rfl] at hb ho hsat hin ⊢
  unfold Proof.MlDsa.Sign.matrixSignMessageContractK at ho
  simp only [abiG_withFns_ptrBits] at hb ho
  try rw [abiG_withFns_ptrBits'] at hb
  try rw [abiG_withFns_ptrBits'] at ho
  unfold Proof.MlDsa.Sign.matrixSignMessageContractK at hsat ⊢
  simp only [abi_withFns_ptrBits] at hsat ⊢
  try rw [abi_withFns_ptrBits'] at hsat
  try rw [abi_withFns_ptrBits']
  exact goFramed_scrubKsSP (goPair_fnsG (Nat.le_of_ble_eq_true rfl)) hb ho (VG.X86_64.forward_spSafeG hsp)
    (forward_depth hd) (Nat.le_refl _) (fun _ _ hp n hn => VG.X86_64.Scrub.fns_pub hp n (hin n hn)) hsat (by decide)

/-- `Spec.MlDsa.matrixSignMessage44Api`'s function as emitted over `v` meets its contract in constant time
and returns without secret residue. -/
theorem matrixSignMessage44_scrubbed (v : ArithImpl) (V : Variant) (d : String) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa44 .matrix)
      ((Spec.MlDsa.matrixSignMessage44Api).contract (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa44)) 320) 32 :=
  (matrixSignMessage44_scrubbedK v V d).post_mono id fun _ _ _ _ _ _ _ _ _ _ _ h => h.1

/-- What `Spec.MlDsa.matrixSignMessage44Api`'s function as emitted over `v` leaves in `scratch` is public. -/
theorem matrixSignMessage44_public (v : ArithImpl) (V : Variant) (d : String) :
    (Spec.MlDsa.matrixSignMessageScratchOut Spec.MlDsa.mlDsa44).Of (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa44))
      (Impl.MlDsa.X86_64.Fn.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa44 .matrix)
      ((Spec.MlDsa.matrixSignMessage44Api).contract (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa44)) 320) :=
  Proof.MlDsa.Sign.matrixSignMessage_public (matrixSignMessage44_scrubbedK v V d).verified

theorem matrixSignMessage44_spSafe (v : ArithImpl) (V : Variant) (d : String) :
    (Impl.MlDsa.X86_64.Fn.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa44 .matrix).all
      (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe (scrubKs_spSafe (VG.X86_64.forward_spSafeG (Proof.MlDsa.X86_64.Message.signMessage_spSafe (spongeOf_ok v V) (shared44_sp v V (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body")) .matrix)))

theorem body65_eq (v : ArithImpl) (K : Callee) :
    Impl.MlDsa.X86_64.Sign.sign (primsWith v.code true K) Spec.MlDsa.mlDsa65 =
      fillI (sigmaV v.code K 5) (Impl.MlDsa.X86_64.Sign.sign (primsE true) Spec.MlDsa.mlDsa65) := by
  kernel_rfl

theorem stub65_ins : (Impl.MlDsa.X86_64.Sign.sign (primsE true) Spec.MlDsa.mlDsa65).allInstrs
    (Ins VecLevel.sse.level) = true := (by lit_decide : Sign.sign65V.allInstrs (Ins VecLevel.sse.level) = true)

theorem stub65_inames : (UpperLock.inames (Impl.MlDsa.X86_64.Sign.sign (primsE true) Spec.MlDsa.mlDsa65)).all
    (fun n => decide (n ∈ Impl.MlDsa.X86_64.Sign.slotNames (primsE true) 5)) = true :=
  (by lit_decide : (UpperLock.inames Sign.sign65V).all
    (fun n => decide (n ∈ Impl.MlDsa.X86_64.Sign.slotNames (primsE true) 5)) = true)

/-- What the cleanup needs of the entry of `v`'s variant of ML-DSA-65's signing, which calls the body `b`. -/
theorem shared65 (v : ArithImpl) (V : Variant) (b : String) :
    (Impl.MlDsa.X86_64.Fn.signShared b (primsWith v.code true V.callee) Spec.MlDsa.mlDsa65).allInstrs (Ins (vlevel v V).level) = true ∧
      ∀ n ∈ UpperLock.inames (Impl.MlDsa.X86_64.Fn.signShared b (primsWith v.code true V.callee) Spec.MlDsa.mlDsa65),
        n ∈ Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa65 := by
  obtain ⟨h1, h2⟩ := body_side v V (p := Spec.MlDsa.mlDsa65) (by decide) (body65_eq v V.callee) stub65_ins stub65_inames
  exact ⟨shared_ins h1, by rw [Impl.MlDsa.X86_64.Fn.signShared, shared_inames]; exact h2⟩

theorem shared65_sp (v : ArithImpl) (V : Variant) (b : String) :
    (Impl.MlDsa.X86_64.Fn.signShared b (primsWith v.code true V.callee) Spec.MlDsa.mlDsa65).all (fun i => !isa.writesSp i) = true :=
  Proof.MlDsa.X86_64.Message.signVia_spSafe (Proof.MlDsa.X86_64.Sign.sign_spSafe v V.toPermutation (.inr (.inl rfl)))

/-- `sign65_scrubbed`, with what it leaves in `scratch`. -/
theorem sign65_scrubbedK (v : ArithImpl) (V : Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.signEntry (vlevel v V) (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa65 .encoded)
      (Proof.MlDsa.Sign.signContractK Spec.MlDsa.mlDsa65 (Proof.MlDsa.X86_64.Sign.keepNX Spec.MlDsa.mlDsa65) (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa65)) 216) 32 := by
  have hsat : ∃ s, (Proof.MlDsa.Sign.signContractK Spec.MlDsa.mlDsa65 (Proof.MlDsa.X86_64.Sign.keepNX Spec.MlDsa.mlDsa65) X86_64.abi 216).pre s :=
    let ⟨s, hs⟩ := VG.Proof.MlDsa.X86_64.Sign.sign_sat16 (.inr (.inl rfl)); ⟨s, hs⟩
  have hs := shared65 v V (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body")
  obtain ⟨hlv, hmx, hfp⟩ := allInstrs_level (Nat.le_refl _) (entry_ins (n := (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx)) (key := .encoded) hs.1)
  exact goVerifiedScrubbedAllFns (vlevel v V) (Proof.MlDsa.X86_64.Message.signEntryV_verifiedK v V.toPermutation (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _ _)
    (PostOut.withFns (VG.Proof.MlDsa.X86_64.Scrub.signOutK Spec.MlDsa.mlDsa65 _ _)) (Proof.MlDsa.X86_64.Message.signEntry_spSafe (shared65_sp v V (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body")) .encoded)
    (by rw [entry_depth]; have : Code.x86_64Depth (Impl.MlDsa.X86_64.Fn.signShared (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa65) ≤ 192 := (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body")).depth; omega_using [this]) hlv (mxSame_of_noLoad hmx) (by rw [entry_inames]; exact hs.2) hfp
      hsat (by decide) (by decide)

/-- `Spec.MlDsa.sign65Api`'s function as emitted over `v` meets its contract in constant time
and returns without secret residue. -/
theorem sign65_scrubbed (v : ArithImpl) (V : Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.signEntry (vlevel v V) (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa65 .encoded)
      ((Spec.MlDsa.sign65Api).contract (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa65)) 216) 32 :=
  (sign65_scrubbedK v V).post_mono id fun _ _ _ _ _ _ _ _ h => h.1

/-- What `Spec.MlDsa.sign65Api`'s function as emitted over `v` leaves in `scratch` is public. -/
theorem sign65_public (v : ArithImpl) (V : Variant) :
    (Spec.MlDsa.signScratchOut Spec.MlDsa.mlDsa65).Of (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa65))
      (Impl.MlDsa.X86_64.Fn.signEntry (vlevel v V) (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa65 .encoded)
      ((Spec.MlDsa.sign65Api).contract (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa65)) 216) :=
  Proof.MlDsa.Sign.sign_public (sign65_scrubbedK v V).verified

theorem sign65_spSafe (v : ArithImpl) (V : Variant) :
    (Impl.MlDsa.X86_64.Fn.signEntry (vlevel v V) (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa65 .encoded).all
      (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe <| scrubKs_spSafe (Proof.MlDsa.X86_64.Message.signEntry_spSafe (shared65_sp v V (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body")) .encoded)

/-- `matrixSign65_scrubbed`, with what it leaves in `scratch`. -/
theorem matrixSign65_scrubbedK (v : ArithImpl) (V : Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.signEntry (vlevel v V) (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa65 .matrix)
      (Proof.MlDsa.Sign.matrixSignContractK Spec.MlDsa.mlDsa65 (Proof.MlDsa.X86_64.Sign.keepNXM Spec.MlDsa.mlDsa65) (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa65)) 216) 32 := by
  have hsat : ∃ s, (Proof.MlDsa.Sign.matrixSignContractK Spec.MlDsa.mlDsa65 (Proof.MlDsa.X86_64.Sign.keepNXM Spec.MlDsa.mlDsa65) X86_64.abi 216).pre s :=
    let ⟨s, hs⟩ := VG.Proof.MlDsa.X86_64.Sign.matrixSign_sat16 (.inr (.inl rfl)); ⟨s, hs⟩
  have hs := shared65 v V (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body")
  obtain ⟨hlv, hmx, hfp⟩ := allInstrs_level (Nat.le_refl _) (entry_ins (n := (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx)) (key := .matrix) hs.1)
  exact goVerifiedScrubbedAllFns (vlevel v V) (Proof.MlDsa.X86_64.Message.signMatrixEntryV_verifiedK v V.toPermutation (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _ _)
    (PostOut.withFns (VG.Proof.MlDsa.X86_64.Scrub.matrixSignOutK Spec.MlDsa.mlDsa65 _ _)) (Proof.MlDsa.X86_64.Message.signEntry_spSafe (shared65_sp v V (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body")) .matrix)
    (by rw [entry_depth]; have : Code.x86_64Depth (Impl.MlDsa.X86_64.Fn.signShared (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa65) ≤ 192 := (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body")).depth; omega_using [this]) hlv (mxSame_of_noLoad hmx) (by rw [entry_inames]; exact hs.2) hfp
      hsat (by decide) (by decide)

/-- `Spec.MlDsa.matrixSign65Api`'s function as emitted over `v` meets its contract in constant time
and returns without secret residue. -/
theorem matrixSign65_scrubbed (v : ArithImpl) (V : Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.signEntry (vlevel v V) (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa65 .matrix)
      ((Spec.MlDsa.matrixSign65Api).contract (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa65)) 216) 32 :=
  (matrixSign65_scrubbedK v V).post_mono id fun _ _ _ _ _ _ _ _ h => h.1

/-- What `Spec.MlDsa.matrixSign65Api`'s function as emitted over `v` leaves in `scratch` is public. -/
theorem matrixSign65_public (v : ArithImpl) (V : Variant) :
    (Spec.MlDsa.matrixSignScratchOut Spec.MlDsa.mlDsa65).Of (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa65))
      (Impl.MlDsa.X86_64.Fn.signEntry (vlevel v V) (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa65 .matrix)
      ((Spec.MlDsa.matrixSign65Api).contract (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa65)) 216) :=
  Proof.MlDsa.Sign.matrixSign_public (matrixSign65_scrubbedK v V).verified

theorem matrixSign65_spSafe (v : ArithImpl) (V : Variant) :
    (Impl.MlDsa.X86_64.Fn.signEntry (vlevel v V) (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa65 .matrix).all
      (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe <| scrubKs_spSafe (Proof.MlDsa.X86_64.Message.signEntry_spSafe (shared65_sp v V (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body")) .matrix)

/-- `signMessage65_scrubbed`, with what it leaves in `scratch`. -/
theorem signMessage65_scrubbedK (v : ArithImpl) (V : Variant) (d : String) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa65 .encoded)
      (Proof.MlDsa.Sign.signMessageContractK Spec.MlDsa.mlDsa65 (Proof.MlDsa.X86_64.Message.keepMsg Spec.MlDsa.mlDsa65 .encoded 0) (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa65)) 320) 32 := by
  have hs := shared65 v V (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body")
  obtain ⟨hlv, hmx, hfp⟩ := allInstrs_level (Nat.le_refl _) (forward_ins (d := d) (signMessage_ins (spongeOf_side v V) (n := (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx)) .encoded hs.1))
  have hsp := Proof.MlDsa.X86_64.Message.signMessage_spSafe (spongeOf_ok v V) (shared65_sp v V (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body")) .encoded (p := Spec.MlDsa.mlDsa65) (n := (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx))
  have hd := signMessage_depth (spongeOf_side v V) (n := (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx)) (p := Spec.MlDsa.mlDsa65) (key := .encoded) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body")).depth
  have hin : ∀ n ∈ UpperLock.inames (Impl.ForwardCall.X86_64.forwardG 24 16 2 d (Impl.MlDsa.X86_64.Message.signMessage (.ofPrims (primsWith v.code true V.callee)) (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Impl.MlDsa.X86_64.Fn.signShared (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa65) Spec.MlDsa.mlDsa65 .encoded)),
      n ∈ Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa65 := by
    rw [forward_inames, signMessage_inames (spongeOf_side v V)]; exact hs.2
  have hb := verifiedScrubbedAllA (lm := Impl.MlDsa.X86_64.Fn.signLm Spec.MlDsa.mlDsa65 (vlevel v V) .encoded) (rb := 32)
    (scrubAbiCore_abiG_fns 16 _ _) (vlevel v V)
    (Proof.MlDsa.X86_64.Message.signMessageFwd_verifiedFGK (spongeOf_ok v V) (d := d) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hsp hd)
    (VG.Proof.MlDsa.X86_64.Scrub.signMessageOutGK Spec.MlDsa.mlDsa65 _ _ _) (VG.X86_64.forward_spSafeG hsp)
    (forward_depth hd) hlv (mxSame_of_noLoad hmx) (fun _ _ hp n hn => (Abi.pub_withFns_iff.mp hp).2 n (hin n hn)) hfp rfl
  have ho := VG.Proof.MlDsa.X86_64.Scrub.signMessageOutGK Spec.MlDsa.mlDsa65 304 (Proof.MlDsa.X86_64.Message.keepMsg Spec.MlDsa.mlDsa65 .encoded 0) (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa65)
  have hsat : ∃ s, (Proof.MlDsa.Sign.signMessageContractK Spec.MlDsa.mlDsa65 (Proof.MlDsa.X86_64.Message.keepMsg Spec.MlDsa.mlDsa65 .encoded 0) (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa65)) 320).pre s :=
    (Proof.MlDsa.X86_64.Message.signMessage_sat320 (p := Spec.MlDsa.mlDsa65) (List.mem_cons_of_mem _ (List.mem_cons_self ..))).imp fun _ h => h
  show VerifiedScrubbed target _ (Proof.MlDsa.Sign.signMessageContractK Spec.MlDsa.mlDsa65 (Proof.MlDsa.X86_64.Message.keepMsg Spec.MlDsa.mlDsa65 .encoded 0) (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa65)) 320) 32
  rw [show Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa65 = _ :: _ from rfl] at hb ho hsat hin ⊢
  unfold Proof.MlDsa.Sign.signMessageContractK at ho
  simp only [abiG_withFns_ptrBits] at hb ho
  try rw [abiG_withFns_ptrBits'] at hb
  try rw [abiG_withFns_ptrBits'] at ho
  unfold Proof.MlDsa.Sign.signMessageContractK at hsat ⊢
  simp only [abi_withFns_ptrBits] at hsat ⊢
  try rw [abi_withFns_ptrBits'] at hsat
  try rw [abi_withFns_ptrBits']
  exact goFramed_scrubKsSP (goPair_fnsG (Nat.le_of_ble_eq_true rfl)) hb ho (VG.X86_64.forward_spSafeG hsp)
    (forward_depth hd) (Nat.le_refl _) (fun _ _ hp n hn => VG.X86_64.Scrub.fns_pub hp n (hin n hn)) hsat (by decide)

/-- `Spec.MlDsa.signMessage65Api`'s function as emitted over `v` meets its contract in constant time
and returns without secret residue. -/
theorem signMessage65_scrubbed (v : ArithImpl) (V : Variant) (d : String) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa65 .encoded)
      ((Spec.MlDsa.signMessage65Api).contract (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa65)) 320) 32 :=
  (signMessage65_scrubbedK v V d).post_mono id fun _ _ _ _ _ _ _ _ _ _ _ h => h.1

/-- What `Spec.MlDsa.signMessage65Api`'s function as emitted over `v` leaves in `scratch` is public. -/
theorem signMessage65_public (v : ArithImpl) (V : Variant) (d : String) :
    (Spec.MlDsa.signMessageScratchOut Spec.MlDsa.mlDsa65).Of (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa65))
      (Impl.MlDsa.X86_64.Fn.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa65 .encoded)
      ((Spec.MlDsa.signMessage65Api).contract (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa65)) 320) :=
  Proof.MlDsa.Sign.signMessage_public (signMessage65_scrubbedK v V d).verified

theorem signMessage65_spSafe (v : ArithImpl) (V : Variant) (d : String) :
    (Impl.MlDsa.X86_64.Fn.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa65 .encoded).all
      (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe (scrubKs_spSafe (VG.X86_64.forward_spSafeG (Proof.MlDsa.X86_64.Message.signMessage_spSafe (spongeOf_ok v V) (shared65_sp v V (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body")) .encoded)))

/-- `matrixSignMessage65_scrubbed`, with what it leaves in `scratch`. -/
theorem matrixSignMessage65_scrubbedK (v : ArithImpl) (V : Variant) (d : String) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa65 .matrix)
      (Proof.MlDsa.Sign.matrixSignMessageContractK Spec.MlDsa.mlDsa65 (Proof.MlDsa.X86_64.Message.keepMsg Spec.MlDsa.mlDsa65 .matrix) (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa65)) 320) 32 := by
  have hs := shared65 v V (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body")
  obtain ⟨hlv, hmx, hfp⟩ := allInstrs_level (Nat.le_refl _) (forward_ins (d := d) (signMessage_ins (spongeOf_side v V) (n := (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx)) .matrix hs.1))
  have hsp := Proof.MlDsa.X86_64.Message.signMessage_spSafe (spongeOf_ok v V) (shared65_sp v V (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body")) .matrix (p := Spec.MlDsa.mlDsa65) (n := (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx))
  have hd := signMessage_depth (spongeOf_side v V) (n := (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx)) (p := Spec.MlDsa.mlDsa65) (key := .matrix) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body")).depth
  have hin : ∀ n ∈ UpperLock.inames (Impl.ForwardCall.X86_64.forwardG 24 16 2 d (Impl.MlDsa.X86_64.Message.signMessage (.ofPrims (primsWith v.code true V.callee)) (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Impl.MlDsa.X86_64.Fn.signShared (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa65) Spec.MlDsa.mlDsa65 .matrix)),
      n ∈ Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa65 := by
    rw [forward_inames, signMessage_inames (spongeOf_side v V)]; exact hs.2
  have hb := verifiedScrubbedAllA (lm := Impl.MlDsa.X86_64.Fn.signLm Spec.MlDsa.mlDsa65 (vlevel v V) .matrix) (rb := 32)
    (scrubAbiCore_abiG_fns 16 _ _) (vlevel v V)
    (Proof.MlDsa.X86_64.Message.signMessageMatrixFwd_verifiedFGK (spongeOf_ok v V) (d := d) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hsp hd)
    (VG.Proof.MlDsa.X86_64.Scrub.matrixSignMessageOutGK Spec.MlDsa.mlDsa65 _ _ _) (VG.X86_64.forward_spSafeG hsp)
    (forward_depth hd) hlv (mxSame_of_noLoad hmx) (fun _ _ hp n hn => (Abi.pub_withFns_iff.mp hp).2 n (hin n hn)) hfp rfl
  have ho := VG.Proof.MlDsa.X86_64.Scrub.matrixSignMessageOutGK Spec.MlDsa.mlDsa65 304 (Proof.MlDsa.X86_64.Message.keepMsg Spec.MlDsa.mlDsa65 .matrix) (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa65)
  have hsat : ∃ s, (Proof.MlDsa.Sign.matrixSignMessageContractK Spec.MlDsa.mlDsa65 (Proof.MlDsa.X86_64.Message.keepMsg Spec.MlDsa.mlDsa65 .matrix) (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa65)) 320).pre s :=
    (Proof.MlDsa.X86_64.Message.signMessageMatrix_sat320 (p := Spec.MlDsa.mlDsa65) (List.mem_cons_of_mem _ (List.mem_cons_self ..))).imp fun _ h => h
  show VerifiedScrubbed target _ (Proof.MlDsa.Sign.matrixSignMessageContractK Spec.MlDsa.mlDsa65 (Proof.MlDsa.X86_64.Message.keepMsg Spec.MlDsa.mlDsa65 .matrix) (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa65)) 320) 32
  rw [show Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa65 = _ :: _ from rfl] at hb ho hsat hin ⊢
  unfold Proof.MlDsa.Sign.matrixSignMessageContractK at ho
  simp only [abiG_withFns_ptrBits] at hb ho
  try rw [abiG_withFns_ptrBits'] at hb
  try rw [abiG_withFns_ptrBits'] at ho
  unfold Proof.MlDsa.Sign.matrixSignMessageContractK at hsat ⊢
  simp only [abi_withFns_ptrBits] at hsat ⊢
  try rw [abi_withFns_ptrBits'] at hsat
  try rw [abi_withFns_ptrBits']
  exact goFramed_scrubKsSP (goPair_fnsG (Nat.le_of_ble_eq_true rfl)) hb ho (VG.X86_64.forward_spSafeG hsp)
    (forward_depth hd) (Nat.le_refl _) (fun _ _ hp n hn => VG.X86_64.Scrub.fns_pub hp n (hin n hn)) hsat (by decide)

/-- `Spec.MlDsa.matrixSignMessage65Api`'s function as emitted over `v` meets its contract in constant time
and returns without secret residue. -/
theorem matrixSignMessage65_scrubbed (v : ArithImpl) (V : Variant) (d : String) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa65 .matrix)
      ((Spec.MlDsa.matrixSignMessage65Api).contract (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa65)) 320) 32 :=
  (matrixSignMessage65_scrubbedK v V d).post_mono id fun _ _ _ _ _ _ _ _ _ _ _ h => h.1

/-- What `Spec.MlDsa.matrixSignMessage65Api`'s function as emitted over `v` leaves in `scratch` is public. -/
theorem matrixSignMessage65_public (v : ArithImpl) (V : Variant) (d : String) :
    (Spec.MlDsa.matrixSignMessageScratchOut Spec.MlDsa.mlDsa65).Of (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa65))
      (Impl.MlDsa.X86_64.Fn.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa65 .matrix)
      ((Spec.MlDsa.matrixSignMessage65Api).contract (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa65)) 320) :=
  Proof.MlDsa.Sign.matrixSignMessage_public (matrixSignMessage65_scrubbedK v V d).verified

theorem matrixSignMessage65_spSafe (v : ArithImpl) (V : Variant) (d : String) :
    (Impl.MlDsa.X86_64.Fn.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa65 .matrix).all
      (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe (scrubKs_spSafe (VG.X86_64.forward_spSafeG (Proof.MlDsa.X86_64.Message.signMessage_spSafe (spongeOf_ok v V) (shared65_sp v V (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body")) .matrix)))

theorem body87_eq (v : ArithImpl) (K : Callee) :
    Impl.MlDsa.X86_64.Sign.sign (primsWith v.code true K) Spec.MlDsa.mlDsa87 =
      fillI (sigmaV v.code K 7) (Impl.MlDsa.X86_64.Sign.sign (primsE true) Spec.MlDsa.mlDsa87) := by
  kernel_rfl

theorem stub87_ins : (Impl.MlDsa.X86_64.Sign.sign (primsE true) Spec.MlDsa.mlDsa87).allInstrs
    (Ins VecLevel.sse.level) = true := (by lit_decide : Sign.sign87V.allInstrs (Ins VecLevel.sse.level) = true)

theorem stub87_inames : (UpperLock.inames (Impl.MlDsa.X86_64.Sign.sign (primsE true) Spec.MlDsa.mlDsa87)).all
    (fun n => decide (n ∈ Impl.MlDsa.X86_64.Sign.slotNames (primsE true) 7)) = true :=
  (by lit_decide : (UpperLock.inames Sign.sign87V).all
    (fun n => decide (n ∈ Impl.MlDsa.X86_64.Sign.slotNames (primsE true) 7)) = true)

/-- What the cleanup needs of the entry of `v`'s variant of ML-DSA-87's signing, which calls the body `b`. -/
theorem shared87 (v : ArithImpl) (V : Variant) (b : String) :
    (Impl.MlDsa.X86_64.Fn.signShared b (primsWith v.code true V.callee) Spec.MlDsa.mlDsa87).allInstrs (Ins (vlevel v V).level) = true ∧
      ∀ n ∈ UpperLock.inames (Impl.MlDsa.X86_64.Fn.signShared b (primsWith v.code true V.callee) Spec.MlDsa.mlDsa87),
        n ∈ Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa87 := by
  obtain ⟨h1, h2⟩ := body_side v V (p := Spec.MlDsa.mlDsa87) (by decide) (body87_eq v V.callee) stub87_ins stub87_inames
  exact ⟨shared_ins h1, by rw [Impl.MlDsa.X86_64.Fn.signShared, shared_inames]; exact h2⟩

theorem shared87_sp (v : ArithImpl) (V : Variant) (b : String) :
    (Impl.MlDsa.X86_64.Fn.signShared b (primsWith v.code true V.callee) Spec.MlDsa.mlDsa87).all (fun i => !isa.writesSp i) = true :=
  Proof.MlDsa.X86_64.Message.signVia_spSafe (Proof.MlDsa.X86_64.Sign.sign_spSafe v V.toPermutation (.inr (.inr rfl)))

/-- `sign87_scrubbed`, with what it leaves in `scratch`. -/
theorem sign87_scrubbedK (v : ArithImpl) (V : Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.signEntry (vlevel v V) (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa87 .encoded)
      (Proof.MlDsa.Sign.signContractK Spec.MlDsa.mlDsa87 (Proof.MlDsa.X86_64.Sign.keepNX Spec.MlDsa.mlDsa87) (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa87)) 216) 32 := by
  have hsat : ∃ s, (Proof.MlDsa.Sign.signContractK Spec.MlDsa.mlDsa87 (Proof.MlDsa.X86_64.Sign.keepNX Spec.MlDsa.mlDsa87) X86_64.abi 216).pre s :=
    let ⟨s, hs⟩ := VG.Proof.MlDsa.X86_64.Sign.sign_sat16 (.inr (.inr rfl)); ⟨s, hs⟩
  have hs := shared87 v V (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body")
  obtain ⟨hlv, hmx, hfp⟩ := allInstrs_level (Nat.le_refl _) (entry_ins (n := (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx)) (key := .encoded) hs.1)
  exact goVerifiedScrubbedAllFns (vlevel v V) (Proof.MlDsa.X86_64.Message.signEntryV_verifiedK v V.toPermutation (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) _ _)
    (PostOut.withFns (VG.Proof.MlDsa.X86_64.Scrub.signOutK Spec.MlDsa.mlDsa87 _ _)) (Proof.MlDsa.X86_64.Message.signEntry_spSafe (shared87_sp v V (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body")) .encoded)
    (by rw [entry_depth]; have : Code.x86_64Depth (Impl.MlDsa.X86_64.Fn.signShared (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa87) ≤ 192 := (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body")).depth; omega_using [this]) hlv (mxSame_of_noLoad hmx) (by rw [entry_inames]; exact hs.2) hfp
      hsat (by decide) (by decide)

/-- `Spec.MlDsa.sign87Api`'s function as emitted over `v` meets its contract in constant time
and returns without secret residue. -/
theorem sign87_scrubbed (v : ArithImpl) (V : Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.signEntry (vlevel v V) (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa87 .encoded)
      ((Spec.MlDsa.sign87Api).contract (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa87)) 216) 32 :=
  (sign87_scrubbedK v V).post_mono id fun _ _ _ _ _ _ _ _ h => h.1

/-- What `Spec.MlDsa.sign87Api`'s function as emitted over `v` leaves in `scratch` is public. -/
theorem sign87_public (v : ArithImpl) (V : Variant) :
    (Spec.MlDsa.signScratchOut Spec.MlDsa.mlDsa87).Of (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa87))
      (Impl.MlDsa.X86_64.Fn.signEntry (vlevel v V) (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa87 .encoded)
      ((Spec.MlDsa.sign87Api).contract (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa87)) 216) :=
  Proof.MlDsa.Sign.sign_public (sign87_scrubbedK v V).verified

theorem sign87_spSafe (v : ArithImpl) (V : Variant) :
    (Impl.MlDsa.X86_64.Fn.signEntry (vlevel v V) (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa87 .encoded).all
      (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe <| scrubKs_spSafe (Proof.MlDsa.X86_64.Message.signEntry_spSafe (shared87_sp v V (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body")) .encoded)

/-- `matrixSign87_scrubbed`, with what it leaves in `scratch`. -/
theorem matrixSign87_scrubbedK (v : ArithImpl) (V : Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.signEntry (vlevel v V) (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa87 .matrix)
      (Proof.MlDsa.Sign.matrixSignContractK Spec.MlDsa.mlDsa87 (Proof.MlDsa.X86_64.Sign.keepNXM Spec.MlDsa.mlDsa87) (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa87)) 216) 32 := by
  have hsat : ∃ s, (Proof.MlDsa.Sign.matrixSignContractK Spec.MlDsa.mlDsa87 (Proof.MlDsa.X86_64.Sign.keepNXM Spec.MlDsa.mlDsa87) X86_64.abi 216).pre s :=
    let ⟨s, hs⟩ := VG.Proof.MlDsa.X86_64.Sign.matrixSign_sat16 (.inr (.inr rfl)); ⟨s, hs⟩
  have hs := shared87 v V (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body")
  obtain ⟨hlv, hmx, hfp⟩ := allInstrs_level (Nat.le_refl _) (entry_ins (n := (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx)) (key := .matrix) hs.1)
  exact goVerifiedScrubbedAllFns (vlevel v V) (Proof.MlDsa.X86_64.Message.signMatrixEntryV_verifiedK v V.toPermutation (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) _ _)
    (PostOut.withFns (VG.Proof.MlDsa.X86_64.Scrub.matrixSignOutK Spec.MlDsa.mlDsa87 _ _)) (Proof.MlDsa.X86_64.Message.signEntry_spSafe (shared87_sp v V (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body")) .matrix)
    (by rw [entry_depth]; have : Code.x86_64Depth (Impl.MlDsa.X86_64.Fn.signShared (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa87) ≤ 192 := (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body")).depth; omega_using [this]) hlv (mxSame_of_noLoad hmx) (by rw [entry_inames]; exact hs.2) hfp
      hsat (by decide) (by decide)

/-- `Spec.MlDsa.matrixSign87Api`'s function as emitted over `v` meets its contract in constant time
and returns without secret residue. -/
theorem matrixSign87_scrubbed (v : ArithImpl) (V : Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.signEntry (vlevel v V) (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa87 .matrix)
      ((Spec.MlDsa.matrixSign87Api).contract (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa87)) 216) 32 :=
  (matrixSign87_scrubbedK v V).post_mono id fun _ _ _ _ _ _ _ _ h => h.1

/-- What `Spec.MlDsa.matrixSign87Api`'s function as emitted over `v` leaves in `scratch` is public. -/
theorem matrixSign87_public (v : ArithImpl) (V : Variant) :
    (Spec.MlDsa.matrixSignScratchOut Spec.MlDsa.mlDsa87).Of (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa87))
      (Impl.MlDsa.X86_64.Fn.signEntry (vlevel v V) (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa87 .matrix)
      ((Spec.MlDsa.matrixSign87Api).contract (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa87)) 216) :=
  Proof.MlDsa.Sign.matrixSign_public (matrixSign87_scrubbedK v V).verified

theorem matrixSign87_spSafe (v : ArithImpl) (V : Variant) :
    (Impl.MlDsa.X86_64.Fn.signEntry (vlevel v V) (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa87 .matrix).all
      (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe <| scrubKs_spSafe (Proof.MlDsa.X86_64.Message.signEntry_spSafe (shared87_sp v V (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body")) .matrix)

/-- `signMessage87_scrubbed`, with what it leaves in `scratch`. -/
theorem signMessage87_scrubbedK (v : ArithImpl) (V : Variant) (d : String) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa87 .encoded)
      (Proof.MlDsa.Sign.signMessageContractK Spec.MlDsa.mlDsa87 (Proof.MlDsa.X86_64.Message.keepMsg Spec.MlDsa.mlDsa87 .encoded 0) (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa87)) 320) 32 := by
  have hs := shared87 v V (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body")
  obtain ⟨hlv, hmx, hfp⟩ := allInstrs_level (Nat.le_refl _) (forward_ins (d := d) (signMessage_ins (spongeOf_side v V) (n := (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx)) .encoded hs.1))
  have hsp := Proof.MlDsa.X86_64.Message.signMessage_spSafe (spongeOf_ok v V) (shared87_sp v V (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body")) .encoded (p := Spec.MlDsa.mlDsa87) (n := (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx))
  have hd := signMessage_depth (spongeOf_side v V) (n := (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx)) (p := Spec.MlDsa.mlDsa87) (key := .encoded) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body")).depth
  have hin : ∀ n ∈ UpperLock.inames (Impl.ForwardCall.X86_64.forwardG 24 16 2 d (Impl.MlDsa.X86_64.Message.signMessage (.ofPrims (primsWith v.code true V.callee)) (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Impl.MlDsa.X86_64.Fn.signShared (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa87) Spec.MlDsa.mlDsa87 .encoded)),
      n ∈ Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa87 := by
    rw [forward_inames, signMessage_inames (spongeOf_side v V)]; exact hs.2
  have hb := verifiedScrubbedAllA (lm := Impl.MlDsa.X86_64.Fn.signLm Spec.MlDsa.mlDsa87 (vlevel v V) .encoded) (rb := 32)
    (scrubAbiCore_abiG_fns 16 _ _) (vlevel v V)
    (Proof.MlDsa.X86_64.Message.signMessageFwd_verifiedFGK (spongeOf_ok v V) (d := d) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) _) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hsp hd)
    (VG.Proof.MlDsa.X86_64.Scrub.signMessageOutGK Spec.MlDsa.mlDsa87 _ _ _) (VG.X86_64.forward_spSafeG hsp)
    (forward_depth hd) hlv (mxSame_of_noLoad hmx) (fun _ _ hp n hn => (Abi.pub_withFns_iff.mp hp).2 n (hin n hn)) hfp rfl
  have ho := VG.Proof.MlDsa.X86_64.Scrub.signMessageOutGK Spec.MlDsa.mlDsa87 304 (Proof.MlDsa.X86_64.Message.keepMsg Spec.MlDsa.mlDsa87 .encoded 0) (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa87)
  have hsat : ∃ s, (Proof.MlDsa.Sign.signMessageContractK Spec.MlDsa.mlDsa87 (Proof.MlDsa.X86_64.Message.keepMsg Spec.MlDsa.mlDsa87 .encoded 0) (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa87)) 320).pre s :=
    (Proof.MlDsa.X86_64.Message.signMessage_sat320 (p := Spec.MlDsa.mlDsa87) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))).imp fun _ h => h
  show VerifiedScrubbed target _ (Proof.MlDsa.Sign.signMessageContractK Spec.MlDsa.mlDsa87 (Proof.MlDsa.X86_64.Message.keepMsg Spec.MlDsa.mlDsa87 .encoded 0) (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa87)) 320) 32
  rw [show Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa87 = _ :: _ from rfl] at hb ho hsat hin ⊢
  unfold Proof.MlDsa.Sign.signMessageContractK at ho
  simp only [abiG_withFns_ptrBits] at hb ho
  try rw [abiG_withFns_ptrBits'] at hb
  try rw [abiG_withFns_ptrBits'] at ho
  unfold Proof.MlDsa.Sign.signMessageContractK at hsat ⊢
  simp only [abi_withFns_ptrBits] at hsat ⊢
  try rw [abi_withFns_ptrBits'] at hsat
  try rw [abi_withFns_ptrBits']
  exact goFramed_scrubKsSP (goPair_fnsG (Nat.le_of_ble_eq_true rfl)) hb ho (VG.X86_64.forward_spSafeG hsp)
    (forward_depth hd) (Nat.le_refl _) (fun _ _ hp n hn => VG.X86_64.Scrub.fns_pub hp n (hin n hn)) hsat (by decide)

/-- `Spec.MlDsa.signMessage87Api`'s function as emitted over `v` meets its contract in constant time
and returns without secret residue. -/
theorem signMessage87_scrubbed (v : ArithImpl) (V : Variant) (d : String) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa87 .encoded)
      ((Spec.MlDsa.signMessage87Api).contract (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa87)) 320) 32 :=
  (signMessage87_scrubbedK v V d).post_mono id fun _ _ _ _ _ _ _ _ _ _ _ h => h.1

/-- What `Spec.MlDsa.signMessage87Api`'s function as emitted over `v` leaves in `scratch` is public. -/
theorem signMessage87_public (v : ArithImpl) (V : Variant) (d : String) :
    (Spec.MlDsa.signMessageScratchOut Spec.MlDsa.mlDsa87).Of (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa87))
      (Impl.MlDsa.X86_64.Fn.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa87 .encoded)
      ((Spec.MlDsa.signMessage87Api).contract (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa87)) 320) :=
  Proof.MlDsa.Sign.signMessage_public (signMessage87_scrubbedK v V d).verified

theorem signMessage87_spSafe (v : ArithImpl) (V : Variant) (d : String) :
    (Impl.MlDsa.X86_64.Fn.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa87 .encoded).all
      (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe (scrubKs_spSafe (VG.X86_64.forward_spSafeG (Proof.MlDsa.X86_64.Message.signMessage_spSafe (spongeOf_ok v V) (shared87_sp v V (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body")) .encoded)))

/-- `matrixSignMessage87_scrubbed`, with what it leaves in `scratch`. -/
theorem matrixSignMessage87_scrubbedK (v : ArithImpl) (V : Variant) (d : String) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa87 .matrix)
      (Proof.MlDsa.Sign.matrixSignMessageContractK Spec.MlDsa.mlDsa87 (Proof.MlDsa.X86_64.Message.keepMsg Spec.MlDsa.mlDsa87 .matrix) (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa87)) 320) 32 := by
  have hs := shared87 v V (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body")
  obtain ⟨hlv, hmx, hfp⟩ := allInstrs_level (Nat.le_refl _) (forward_ins (d := d) (signMessage_ins (spongeOf_side v V) (n := (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx)) .matrix hs.1))
  have hsp := Proof.MlDsa.X86_64.Message.signMessage_spSafe (spongeOf_ok v V) (shared87_sp v V (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body")) .matrix (p := Spec.MlDsa.mlDsa87) (n := (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx))
  have hd := signMessage_depth (spongeOf_side v V) (n := (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx)) (p := Spec.MlDsa.mlDsa87) (key := .matrix) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body")).depth
  have hin : ∀ n ∈ UpperLock.inames (Impl.ForwardCall.X86_64.forwardG 24 16 2 d (Impl.MlDsa.X86_64.Message.signMessage (.ofPrims (primsWith v.code true V.callee)) (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Impl.MlDsa.X86_64.Fn.signShared (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa87) Spec.MlDsa.mlDsa87 .matrix)),
      n ∈ Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa87 := by
    rw [forward_inames, signMessage_inames (spongeOf_side v V)]; exact hs.2
  have hb := verifiedScrubbedAllA (lm := Impl.MlDsa.X86_64.Fn.signLm Spec.MlDsa.mlDsa87 (vlevel v V) .matrix) (rb := 32)
    (scrubAbiCore_abiG_fns 16 _ _) (vlevel v V)
    (Proof.MlDsa.X86_64.Message.signMessageMatrixFwd_verifiedFGK (spongeOf_ok v V) (d := d) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) _) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hsp hd)
    (VG.Proof.MlDsa.X86_64.Scrub.matrixSignMessageOutGK Spec.MlDsa.mlDsa87 _ _ _) (VG.X86_64.forward_spSafeG hsp)
    (forward_depth hd) hlv (mxSame_of_noLoad hmx) (fun _ _ hp n hn => (Abi.pub_withFns_iff.mp hp).2 n (hin n hn)) hfp rfl
  have ho := VG.Proof.MlDsa.X86_64.Scrub.matrixSignMessageOutGK Spec.MlDsa.mlDsa87 304 (Proof.MlDsa.X86_64.Message.keepMsg Spec.MlDsa.mlDsa87 .matrix) (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa87)
  have hsat : ∃ s, (Proof.MlDsa.Sign.matrixSignMessageContractK Spec.MlDsa.mlDsa87 (Proof.MlDsa.X86_64.Message.keepMsg Spec.MlDsa.mlDsa87 .matrix) (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa87)) 320).pre s :=
    (Proof.MlDsa.X86_64.Message.signMessageMatrix_sat320 (p := Spec.MlDsa.mlDsa87) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))).imp fun _ h => h
  show VerifiedScrubbed target _ (Proof.MlDsa.Sign.matrixSignMessageContractK Spec.MlDsa.mlDsa87 (Proof.MlDsa.X86_64.Message.keepMsg Spec.MlDsa.mlDsa87 .matrix) (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa87)) 320) 32
  rw [show Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa87 = _ :: _ from rfl] at hb ho hsat hin ⊢
  unfold Proof.MlDsa.Sign.matrixSignMessageContractK at ho
  simp only [abiG_withFns_ptrBits] at hb ho
  try rw [abiG_withFns_ptrBits'] at hb
  try rw [abiG_withFns_ptrBits'] at ho
  unfold Proof.MlDsa.Sign.matrixSignMessageContractK at hsat ⊢
  simp only [abi_withFns_ptrBits] at hsat ⊢
  try rw [abi_withFns_ptrBits'] at hsat
  try rw [abi_withFns_ptrBits']
  exact goFramed_scrubKsSP (goPair_fnsG (Nat.le_of_ble_eq_true rfl)) hb ho (VG.X86_64.forward_spSafeG hsp)
    (forward_depth hd) (Nat.le_refl _) (fun _ _ hp n hn => VG.X86_64.Scrub.fns_pub hp n (hin n hn)) hsat (by decide)

/-- `Spec.MlDsa.matrixSignMessage87Api`'s function as emitted over `v` meets its contract in constant time
and returns without secret residue. -/
theorem matrixSignMessage87_scrubbed (v : ArithImpl) (V : Variant) (d : String) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa87 .matrix)
      ((Spec.MlDsa.matrixSignMessage87Api).contract (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa87)) 320) 32 :=
  (matrixSignMessage87_scrubbedK v V d).post_mono id fun _ _ _ _ _ _ _ _ _ _ _ h => h.1

/-- What `Spec.MlDsa.matrixSignMessage87Api`'s function as emitted over `v` leaves in `scratch` is public. -/
theorem matrixSignMessage87_public (v : ArithImpl) (V : Variant) (d : String) :
    (Spec.MlDsa.matrixSignMessageScratchOut Spec.MlDsa.mlDsa87).Of (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa87))
      (Impl.MlDsa.X86_64.Fn.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa87 .matrix)
      ((Spec.MlDsa.matrixSignMessage87Api).contract (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa87)) 320) :=
  Proof.MlDsa.Sign.matrixSignMessage_public (matrixSignMessage87_scrubbedK v V d).verified

theorem matrixSignMessage87_spSafe (v : ArithImpl) (V : Variant) (d : String) :
    (Impl.MlDsa.X86_64.Fn.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa87 .matrix).all
      (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe (scrubKs_spSafe (VG.X86_64.forward_spSafeG (Proof.MlDsa.X86_64.Message.signMessage_spSafe (spongeOf_ok v V) (shared87_sp v V (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body")) .matrix)))

end VG.Proof.MlDsa.X86_64.SignScrub
