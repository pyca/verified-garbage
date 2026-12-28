module

public import VerifiedGarbage.Proof.Framework.X86_64.Taint
public import VerifiedGarbage.Proof.MlDsa.Arith.Representation
public import VerifiedGarbage.Proof.MlDsa.Sign.Bounds
public import VerifiedGarbage.Proof.MlDsa.Sign.Iter
public import VerifiedGarbage.Proof.MlDsa.SmallBits
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.AddWindows
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Backend
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.SmallTable
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Windows
public import VerifiedGarbage.Proof.MlDsa.X86_64.Pack.HintPack
public import VerifiedGarbage.Proof.MlDsa.X86_64.Pack.SimpleBitPack
public import VerifiedGarbage.Proof.MlDsa.X86_64.Pack.Unpack
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.BallCT
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.M4Verified
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejNttShortCT
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.Glue
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.Prims
public import VerifiedGarbage.Proof.MlKem.Bits
public import VerifiedGarbage.Spec.MlDsa
public import VerifiedGarbage.Spec.Sha3
public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.Proof.Zeroize.X86_64Avx
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.MlDsa.Pack.Bits
import VerifiedGarbage.Proof.MlDsa.Sign.Leak
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.VMem
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
import VerifiedGarbage.Proof.MlKem.X86_64.YLanes
import VerifiedGarbage.Proof.Mont.Read
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.AddWindows

/-!
# ML-DSA signing on x86-64: the primitives it calls

The verified x86-64 implementations of the primitives (`prims`), and what the
proofs of signing need of them, with any implementation `v` of the polynomial
arithmetic (`prims_okWithS`), with 32 bytes of stack for each call: their
contracts, and, of the samplers whose result signing branches on, that it
depends only on their public data and that they succeed only if the algorithm
finishes within `maxBounds` (from what their own proofs say they return,
`RejNttShort.correct` and `sampleInBall_correct`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Sign

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Sign
open VG.Proof.MlDsa.Sign
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlDsa.X86_64 (FnOk ArithImpl)
open VG.Impl.MlDsa.X86_64.Arith.Small (TableForm)

/-- The x86-64 implementations of the primitives. -/
def prims : Prims where
  nttFrom := Impl.MlDsa.X86_64.Arith.Backend.sse2.nttFrom
  invNtt := Impl.MlDsa.X86_64.Arith.nttInv
  ball := Impl.MlDsa.X86_64.Sample.sampleInBall .scalar
  highPack := Impl.MlDsa.X86_64.Round.W1.highPack false
  lowBits := Impl.MlDsa.X86_64.Round.lowBits
  normLt := Impl.MlDsa.X86_64.Round.normLt
  hintT0 := Impl.MlDsa.X86_64.Arith.T0.hintT0 .sse
  bitPack := Impl.MlDsa.X86_64.Pack.bitPack
  bitUnpack := Impl.MlDsa.X86_64.Pack.bitUnpack
  hintBitPack := Impl.MlDsa.X86_64.Pack.hintBitPack
  rej8 := Impl.MlDsa.X86_64.Sample.Rej8.rej8 none
  expandMask4 := Impl.MlDsa.X86_64.Sample.Mask4.expandMask4
  expandMask8 := Impl.MlDsa.X86_64.Sample.Mask8.expandMask8 none
  addWin := Impl.MlDsa.X86_64.Arith.Small.addWindows false
  windows := Impl.MlDsa.X86_64.Arith.Small.windows
  smallTable := Impl.MlDsa.X86_64.Arith.Small.smallTable

/-- The primitives, with the polynomial arithmetic of `B`, and the sponge
functions and `SampleInBall` over the permutation `K`, called by their addresses if `vs`
(`Prims.viaSlots`). -/
def primsWith (B : Impl.MlDsa.X86_64.Arith.Backend) (vs : Bool := false)
    (K : Impl.Sha3.X86_64.Stream.Callee := .scalar) : Prims :=
  { prims with
    viaSlots := vs
    absorb := Impl.Sha3.X86_64.Stream.absorbWith K
    pad := Impl.Sha3.X86_64.Stream.padWith K
    squeeze := Impl.Sha3.X86_64.Stream.squeezeWith K
    ksfx := K.suffix
    ball := Impl.MlDsa.X86_64.Sample.sampleInBall K
    ballOf := fun ℓ => if (B.ballState && ℓ == 5) && (B.ahead ℓ).isSome then some (Impl.MlDsa.X86_64.Sample.ballOfState K) else none
    nttFrom := B.nttFrom
    invNtt := B.invNtt
    rej8 := B.rej8
    expandMask4 := B.expandMask4
    expandMask8 := B.expandMask8
    ahead := B.ahead
    highPack := B.highPack
    lowBits := B.lowBits
    normLt := B.normLt
    hintT0 := B.hintT0
    sfx := B.sfx
    asfx := B.asfx
    nsfx := B.nsfx
    montgomery := B.montgomery
    dot4 := B.dot4
    dot5 := B.dot5
    dot7 := B.dot7
    addWin := B.addWin
    windows := B.windows
    smallTable := B.smallTable
    tables := B.tables
    bitPack := B.bitPack
    bitUnpack := B.bitUnpack
    zero := B.zero.code, zeroName := B.zero.name }

/-- The primitives with every function of the polynomial arithmetic and every
sponge function empty, called by their addresses if `vs`. -/
def primsE (vs : Bool := false) : Prims :=
  { primsWith .empty vs with
    absorb := .block [], pad := .block [], squeeze := .block [], ball := .block [], zero := .block [] }

theorem nosp_of {c : Prog isa} (h : c.allInstrs (fun i => !Taint.clobbers i .rsp) = true) : NoSp c := by
  rw [Code.allInstrs_eq] at h
  intro i hi
  simpa using List.all_eq_true.mp h i hi

/-- The stack signing gives each call. -/
abbrev signStack : Nat := 32

/-! ## The samplers' results -/

section
open VG.Proof.MlDsa.X86_64.Sample VG.Proof.MlDsa.Sample

theorem sb_pre (s : State) (h : (sampleInBallContract X86_64.abi 16).pre s) : sbK.pre s := by
  revert s h
  sig_implies_pre [Proof.MlDsa.sampleInBallContract, Proof.MlDsa.sampleInBallSig, sbK, X86_64.abi, X86_64.argRegs]

theorem sb_pub (s₁ s₂ : State) (h : (sampleInBallContract X86_64.abi 16).pub s₁ s₂) :
    tauOf s₁ = tauOf s₂ ∧
      bytesAt s₁.mem (s₁.gpr .rdi) (s₁.gpr .rsi).toNat = bytesAt s₂.mem (s₂.gpr .rdi) (s₂.gpr .rsi).toNat := by
  sig_pub [Proof.MlDsa.sampleInBallContract, Proof.MlDsa.sampleInBallSig, sbK, X86_64.abi, X86_64.argRegs] at h
  obtain ⟨_, hb, _, _, hdx, _, _⟩ := h
  exact ⟨by rw [tauOf, tauOf, hdx], VG.Proof.MlDsa.Sign.leakBytes_inj hb⟩

theorem sb_ret (Q : Proof.Sha3.X86_64.Permutation) {s s' : State} {tr : List Leak} (h : (sampleInBallContract X86_64.abi 16).pre s)
    (e : Exec isa (Impl.MlDsa.X86_64.Sample.sampleInBall Q.callee) s tr s') :
    (s'.gpr .rax).setWidth 32 =
      if (ballFold (tauOf s) (H (bytesAt s.mem (s.gpr .rdi) (s.gpr .rsi).toNat) 272)).2 = 256 then 1 else 0 := by
  obtain ⟨_, _, e', _, hq⟩ := sampleInBall_correct Q s (sb_pre s h)
  obtain ⟨-, rfl⟩ := Exec.det e e'
  exact hq.1

end

/-- The same of the function that starts from the state that absorbed `c̃`. -/
theorem sbs_ret (Q : Proof.Sha3.X86_64.Permutation) {s s' : State} {tr : List Leak} (h : (Sample.ballContract true 16).pre s)
    (e : Exec isa (Impl.MlDsa.X86_64.Sample.ballOfState Q.callee) s tr s') :
    (s'.gpr .rax).setWidth 32 =
      if (Proof.MlDsa.Sample.ballFold (Sample.tauOf s) (H (bytesAt s.mem (s.gpr .rdi) (s.gpr .rsi).toNat) 272)).2 = 256 then 1 else 0 := by
  obtain ⟨_, _, e', _, hq⟩ := Sample.ballOfState_correct Q s (sb_pre s h.1) (h.2 rfl)
  obtain ⟨-, rfl⟩ := Exec.det e e'
  exact hq.1

/-- What holds of the two samplers of a challenge holds of the one signing calls. -/
theorem ballFn_cases (B : Impl.MlDsa.X86_64.Arith.Backend) (vs : Bool) (K : Impl.Sha3.X86_64.Stream.Callee) (ℓ : Nat)
    {m : Bool → Prog isa → Prop} (h1 : m true (Impl.MlDsa.X86_64.Sample.ballOfState K))
    (h0 : m false (Impl.MlDsa.X86_64.Sample.sampleInBall K)) :
    m ((primsWith B vs K).ballOf ℓ).isSome ((primsWith B vs K).ballFn ℓ).2 := by
  have h : (primsWith B vs K).ballOf ℓ = some (Impl.MlDsa.X86_64.Sample.ballOfState K) ∨ (primsWith B vs K).ballOf ℓ = none := by
    show (if (B.ballState && ℓ == 5) && (B.ahead ℓ).isSome then some _ else none) = _ ∨ _ = _
    split
    · exact .inl rfl
    · rename_i h; exact .inr (ite_eq_right h)
  unfold Prims.ballFn
  rcases h with h | h <;> rw [h]
  exacts [h1, h0]

/-- The sampler of the challenge starts from a state only for ML-DSA-65, beside masks sampled ahead. -/
theorem ballOf_some {B : Impl.MlDsa.X86_64.Arith.Backend} {vs : Bool} {K : Impl.Sha3.X86_64.Stream.Callee} {ℓ : Nat}
    (h : ((primsWith B vs K).ballOf ℓ).isSome = true) : (B.ahead ℓ).isSome = true ∧ ℓ = 5 := by
  by_cases e : ((B.ballState && ℓ == 5) && (B.ahead ℓ).isSome) = true
  · simp only [Bool.and_eq_true, beq_iff_eq] at e
    exact ⟨e.2, e.1.2⟩
  · rw [show (primsWith B vs K).ballOf ℓ = none from ite_eq_right e] at h; cases h

theorem ballOf_ahead {B : Impl.MlDsa.X86_64.Arith.Backend} {vs : Bool} {K : Impl.Sha3.X86_64.Stream.Callee} {ℓ : Nat} {c : Prog isa}
    (h : B.ahead ℓ = some c) : ((primsWith B vs K).ballOf ℓ).isSome = (B.ballState && ℓ == 5) := by
  show (if (B.ballState && ℓ == 5) && (B.ahead ℓ).isSome then some _ else none).isSome = _
  rw [h, Option.isSome_some, Bool.and_true]
  cases B.ballState && ℓ == 5 <;> rfl

theorem one_ne_zero32 : (1 : BitVec 32) ≠ 0 := by decide

/-- A function of the polynomial arithmetic satisfies what the proofs of signing need of it. -/
def calleeOf {k : Nat → Contract isa} {c : Prog isa} (h : FnOk k c) : Callee k signStack c :=
  ⟨0, by decide, h.ver, h.nosp, h.mx, by have := h.depth; unfold signStack; omega_using [this]⟩

/-- The wipe that signing calls, either of the two. -/
def zeroCallee (f : Impl.Zeroize.X86_64.Form) :
    Callee (fun S => Spec.Zeroize.zeroizeContract X86_64.abi S) signStack f.code :=
  match f with
  | .scalar => ⟨0, by decide, Proof.Zeroize.X86_64.verified, nosp_of (by decide), by decide, by decide⟩
  | .avx => ⟨0, by decide, Proof.Zeroize.X86_64.verifiedAvx, nosp_of (by decide), by decide, by decide⟩

/-- The primitives, with the polynomial arithmetic of `v`, satisfy what the
proofs of signing need of them, with the variant's callees named `SL`. -/
def prims_okWithS (v : ArithImpl) (Q : Proof.Sha3.X86_64.Permutation) (vs : Bool) (SL : List String)
    (hsl : SlotsOk (primsWith v.code vs Q.callee) SL) (hT : v.code.tables = tabSL SL) :
    PrimsOk (primsWith v.code vs Q.callee) signStack SL where
  sl := hsl
  keccak := Proof.MlKem.X86_64.SpongeOk.of_permutation Q
  nttFrom := ⟨8, by decide, v.ok.nttFrom.ver, v.ok.nttFrom.nosp, v.ok.nttFrom.mx, by
    have := v.ok.nttFrom.depth
    show 8 * (v.code.nttFrom.depth + 1) ≤ signStack
    unfold signStack; omega_using [this]⟩
  invNtt := calleeOf v.ok.invNtt
  ball := fun ℓ => ⟨16, by decide, ballFn_cases v.code vs Q.callee ℓ (m := fun b c => Verified X86_64.target c (Sample.ballContract b 16))
      (Sample.ballOfState_verified Q) (Sample.Verified.ofBall (Sample.sampleInBall_verified Q)),
    ballFn_cases v.code vs Q.callee ℓ (m := fun _ c => NoSp c) (Sample.ballOfState_nosp Q) (Sample.sampleInBall_nosp Q),
    ballFn_cases v.code vs Q.callee ℓ (m := fun _ c => c.allInstrs (fun i => !touchesMxcsr i) = true) (Sample.ballOfState_noTouch Q)
      (Sample.sampleInBall_noTouch Q),
    ballFn_cases v.code vs Q.callee ℓ (m := fun _ c => 8 * (c.depth + 1) ≤ signStack) (by rw [Sample.ballOfState_depth Q]; decide)
      (by rw [Sample.sampleInBall_depth Q]; decide)⟩
  highPack := calleeOf v.ok.highPack
  lowBits := calleeOf v.ok.lowBits
  normLt := calleeOf v.ok.normLt
  hintT0 := calleeOf v.ok.hintT0
  bitPack := calleeOf v.ok.bitPack
  bitUnpack := calleeOf v.ok.bitUnpack
  hintBitPack := (have h := Proof.MlKem.X86_64.nospMx_of (c := prims.hintBitPack) (by decide +kernel)
    ⟨0, by decide, Proof.MlDsa.X86_64.Pack.hintBitPack_verified, h.1, h.2, by decide +kernel⟩ : Callee _ signStack prims.hintBitPack)
  rej8 := ⟨24, by decide, v.ok.rej8.ver, v.ok.rej8.nosp, v.ok.rej8.mx, by
    have := v.ok.rej8.depth
    show 8 * (v.code.rej8.depth + 1) ≤ signStack
    unfold signStack; omega_using [this]⟩
  expandMask4 := ⟨24, by decide, v.ok.expandMask4.ver, v.ok.expandMask4.nosp, v.ok.expandMask4.mx, by
    have := v.ok.expandMask4.depth
    show 8 * (v.code.expandMask4.depth + 1) ≤ signStack
    unfold signStack; omega_using [this]⟩
  expandMask8 := ⟨24, by decide, v.ok.expandMask8.ver, v.ok.expandMask8.nosp, v.ok.expandMask8.mx, by
    have := v.ok.expandMask8.depth
    show 8 * (v.code.expandMask8.depth + 1) ≤ signStack
    unfold signStack; omega_using [this]⟩
  ahead := fun ℓ _ h => calleeOf (ballOf_ahead (vs := vs) (K := Q.callee) h ▸ v.ok.ahead ℓ _ h)
  dot := fun c hc => calleeOf (v.ok.dot c hc)
  addWin := calleeOf (hT ▸ v.ok.addWin)
  windows := calleeOf (hT ▸ v.ok.windows)
  smallTable := fun η hη => calleeOf (hT ▸ v.ok.smallTable η hη)
  rej8Ret := v.ok.rej8.retPub
  rej8Max := fun s t s' h e h1 k hk => by
    rw [v.ok.rej8.ret _ _ _ h e] at h1
    exact Proof.MlDsa.X86_64.Rej8.rej8Res_max h1 hk (by decide)
  rej8Ex := fun s t s' h e => by
    rw [v.ok.rej8.ret _ _ _ h e]; exact Proof.MlDsa.X86_64.Rej8.rej8Res_iff _ _
  ballRet := fun ℓ => ballFn_cases v.code vs Q.callee ℓ (m := fun b c => RetPub (Sample.ballContract b 16) c)
    (fun s₁ s₂ t₁ t₂ s₁' s₂' ⟨h₁, h₂, hp⟩ e₁ e₂ =>
      ⟨(Sample.ballOfState_verified Q).2.1 s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂,
        show _ = _ by rw [sbs_ret Q h₁ e₁, sbs_ret Q h₂ e₂, (sb_pub s₁ s₂ hp).1, (sb_pub s₁ s₂ hp).2]⟩)
    (fun s₁ s₂ t₁ t₂ s₁' s₂' ⟨h₁, h₂, hp⟩ e₁ e₂ =>
      ⟨(Sample.sampleInBall_verified Q).2.1 s₁ s₂ t₁ t₂ s₁' s₂' h₁.1 h₂.1 hp e₁ e₂,
        show _ = _ by rw [sb_ret Q h₁.1 e₁, sb_ret Q h₂.1 e₂, (sb_pub s₁ s₂ hp).1, (sb_pub s₁ s₂ hp).2]⟩)
  ballMax := fun ℓ => by
    have hm : ∀ {s s' : State}, (s'.gpr .rax).setWidth 32 =
        (if (Proof.MlDsa.Sample.ballFold (Sample.tauOf s) (H (bytesAt s.mem (s.gpr .rdi) (s.gpr .rsi).toNat) 272)).2 = 256 then 1 else 0) →
        (s'.gpr .rax).setWidth 32 = 1 →
        (sampleInBall ((s.gpr .rdx).setWidth 32).toNat maxBounds.ball (bytesAt s.mem (s.gpr .rdi) (s.gpr .rsi).toNat)).isSome := fun {s s'} h h1 => by
      rw [h] at h1
      by_cases hf : (Proof.MlDsa.Sample.ballFold (Sample.tauOf s) (H (bytesAt s.mem (s.gpr .rdi) (s.gpr .rsi).toNat) 272)).2 = 256
      · rw [sampleInBall_mono (show 272 ≤ maxBounds.ball by decide) (Proof.MlDsa.Sample.sampleInBall_some _ (by decide) hf)]; rfl
      · rw [ifn hf] at h1; exact absurd h1.symm one_ne_zero32
    exact ballFn_cases v.code vs Q.callee ℓ (m := fun b c => ∀ s t s', (Sample.ballContract b 16).pre s → Exec isa c s t s' →
        (s'.gpr .rax).setWidth 32 = 1 → (sampleInBall ((s.gpr .rdx).setWidth 32).toNat maxBounds.ball (bytesAt s.mem (s.gpr .rdi) (s.gpr .rsi).toNat)).isSome)
      (fun _ _ _ h e => hm (sbs_ret Q h e)) (fun _ _ _ h e => hm (sb_ret Q h.1 e))
  zero := zeroCallee v.code.zero
  hD := by decide
  hD' := by decide

/-- The callees named for the parameter set's `ℓ` are those the slots hold. -/
theorem slotNames_ok (P : Prims) (ℓ : Nat) : SlotsOk P (slotNames P ℓ) := fun i hi hi' h15 hi'' _ =>
  match i, hi, hi', h15, hi'' with
  | 0, _, _, _, _ => rfl
  | 1, _, _, _, _ => rfl
  | 2, h, _, _, _ => absurd rfl h
  | 3, _, _, _, _ => rfl
  | 4, _, h, _, _ => absurd rfl h
  | 5, _, _, _, _ => rfl
  | 6, _, _, _, _ => rfl
  | 7, _, _, _, _ => rfl
  | 8, _, _, _, _ => rfl
  | 9, _, _, _, _ => rfl
  | 10, _, _, _, _ => rfl
  | 11, _, _, _, _ => rfl
  | 12, _, _, _, _ => rfl
  | 13, _, _, _, _ => rfl
  | 14, _, _, _, _ => rfl
  | 15, _, _, h, _ => absurd rfl h
  | 16, _, _, _, h => absurd rfl h
  | _ + 17, _, _, _, _ => rfl

/-- The name of slot 17 tells the form of the tables. -/
theorem slotNames_tab (P : Prims) (ℓ : Nat) : P.tables = tabSL (slotNames P ℓ) := by
  have e : tabSL (slotNames P ℓ) = if some P.tables.windows = some TableForm.half.windows then .half else .byte := rfl
  rw [e]
  cases P.tables <;> decide

/-- The primitives, with the polynomial arithmetic of `v`, called by their
addresses, which the slots hold for the parameter set's `ℓ`. -/
def prims_okWithV (v : ArithImpl) (Q : Proof.Sha3.X86_64.Permutation) (ℓ : Nat) :
    PrimsOk (primsWith v.code true Q.callee) signStack (slotNames (primsWith v.code true Q.callee) ℓ) :=
  prims_okWithS v Q true _ (slotNames_ok _ ℓ) (slotNames_tab (primsWith v.code true Q.callee) ℓ)

end VG.Proof.MlDsa.X86_64.Sign
