module

public import VerifiedGarbage.Proof.MlDsa.X86_64.Pack.SimpleBitPack
public import VerifiedGarbage.Proof.MlDsa.X86_64.Pack.Unpack
public import VerifiedGarbage.Proof.MlDsa.X86_64.Pack.HintPack
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejNttShortCT
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.M4Verified
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.BallCT
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Backend
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Small
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.Prims
import VerifiedGarbage.Proof.MlDsa.Sign.Leak
public import VerifiedGarbage.Proof.MlDsa.Sign.Bounds
import VerifiedGarbage.Proof.MlKem.X86_64.YLanes
import VerifiedGarbage.Proof.Framework.X86_64.Lit
public import VerifiedGarbage.Proof.Framework.X86_64.Taint
public import VerifiedGarbage.Proof.MlDsa.Arith.Representation
public import VerifiedGarbage.Proof.MlDsa.Sign.Iter
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.Glue
public import VerifiedGarbage.Spec.MlDsa
public import VerifiedGarbage.Spec.Sha3
public import VerifiedGarbage.TCB.X86_64.Target

/-!
# ML-DSA signing on x86-64: the primitives it calls

The verified x86-64 implementations of the primitives (`prims`), and what the
proofs of signing need of them, with any implementation `v` of the polynomial
arithmetic (`prims_okWith`), with 32 bytes of stack for each call: their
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

/-- The x86-64 implementations of the primitives. -/
def prims : Prims where
  ntt := Impl.MlDsa.X86_64.Arith.ntt
  invNtt := Impl.MlDsa.X86_64.Arith.nttInv
  mul := Impl.MlDsa.X86_64.Arith.mul
  add := Impl.MlDsa.X86_64.Arith.add
  sub := Impl.MlDsa.X86_64.Arith.sub
  ball := Impl.MlDsa.X86_64.Sample.sampleInBall
  highPack := Impl.MlDsa.X86_64.Round.W1.highPack false
  lowBits := Impl.MlDsa.X86_64.Round.lowBits
  normLt := Impl.MlDsa.X86_64.Round.normLt
  makeHint := Impl.MlDsa.X86_64.Round.makeHint
  bitPack := Impl.MlDsa.X86_64.Pack.bitPack
  bitUnpack := Impl.MlDsa.X86_64.Pack.bitUnpack
  hintBitPack := Impl.MlDsa.X86_64.Pack.hintBitPack
  rej8 := Impl.MlDsa.X86_64.Sample.Rej8.rej8 none
  expandMask4 := Impl.MlDsa.X86_64.Sample.Mask4.expandMask4
  expandMask8 := Impl.MlDsa.X86_64.Sample.Mask8.expandMask8 none
  addWin := Impl.MlDsa.X86_64.Arith.Small.addWindows false
  windows := Impl.MlDsa.X86_64.Arith.Small.windows
  smallTable := Impl.MlDsa.X86_64.Arith.Small.smallTable

/-- The primitives, with the polynomial arithmetic of `B` and the sponge
functions over the permutation `K`, called by their addresses if `vs`
(`Prims.viaSlots`). -/
def primsWith (B : Impl.MlDsa.X86_64.Arith.Backend) (vs : Bool := false)
    (K : Impl.Sha3.X86_64.Stream.Callee := .scalar) : Prims :=
  { prims with
    viaSlots := vs
    absorb := Impl.Sha3.X86_64.Stream.absorbWith K
    pad := Impl.Sha3.X86_64.Stream.padWith K
    squeeze := Impl.Sha3.X86_64.Stream.squeezeWith K
    ksfx := K.suffix
    ntt := B.ntt
    invNtt := B.invNtt
    mul := B.mul
    add := B.add
    sub := B.sub
    rej8 := B.rej8
    expandMask4 := B.expandMask4
    expandMask8 := B.expandMask8
    highPack := B.highPack
    lowBits := B.lowBits
    normLt := B.normLt
    makeHint := B.makeHint
    sfx := B.sfx
    asfx := B.asfx
    nsfx := B.nsfx
    montgomery := B.montgomery
    dot4 := B.dot4
    dot5 := B.dot5
    dot7 := B.dot7
    addWin := B.addWin
    bitPack := B.bitPack
    bitUnpack := B.bitUnpack }

/-- The primitives with every function of the polynomial arithmetic and every
sponge function empty, called by their addresses if `vs`. -/
def primsE (vs : Bool := false) : Prims :=
  { primsWith .empty vs with absorb := .block [], pad := .block [], squeeze := .block [] }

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

theorem sb_ret {s s' : State} {tr : List Leak} (h : (sampleInBallContract X86_64.abi 16).pre s)
    (e : Exec isa Impl.MlDsa.X86_64.Sample.sampleInBall s tr s') :
    (s'.gpr .rax).setWidth 32 =
      if (ballFold (tauOf s) (H (bytesAt s.mem (s.gpr .rdi) (s.gpr .rsi).toNat) 272)).2 = 256 then 1 else 0 := by
  obtain ⟨_, _, e', _, hq⟩ := sampleInBall_correct s (sb_pre s h)
  obtain ⟨-, rfl⟩ := Exec.det e e'
  exact hq.1

end

theorem one_ne_zero32 : (1 : BitVec 32) ≠ 0 := by decide

/-- A function of the polynomial arithmetic satisfies what the proofs of signing need of it. -/
def calleeOf {k : Nat → Contract isa} {c : Prog isa} (h : FnOk k c) : Callee k signStack c :=
  ⟨0, by decide, h.ver, h.nosp, h.mx, by have := h.depth; unfold signStack; omega_using [this]⟩

/-- The primitives, with the polynomial arithmetic of `v`, satisfy what the
proofs of signing need of them, with the variant's callees named `SL`. -/
def prims_okWithS (v : ArithImpl) (Q : Proof.Sha3.X86_64.Permutation) (vs : Bool) (SL : List String)
    (hsl : SlotsOk (primsWith v.code vs Q.callee) SL) :
    PrimsOk (primsWith v.code vs Q.callee) signStack SL where
  sl := hsl
  keccak := Proof.MlKem.X86_64.SpongeOk.of_permutation Q
  ntt := calleeOf v.ok.ntt
  invNtt := calleeOf v.ok.invNtt
  mul := calleeOf v.ok.mul
  add := calleeOf v.ok.add
  sub := calleeOf v.ok.sub
  ball := (have h := Proof.MlKem.X86_64.nospMx_of (c := prims.ball) (by decide +kernel)
    ⟨16, by decide, Proof.MlDsa.X86_64.Sample.sampleInBall_verified, h.1, h.2, by decide +kernel⟩ : Callee _ signStack prims.ball)
  highPack := calleeOf v.ok.highPack
  lowBits := calleeOf v.ok.lowBits
  normLt := calleeOf v.ok.normLt
  makeHint := calleeOf v.ok.makeHint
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
  dot := fun c hc => calleeOf (v.ok.dot c hc)
  addWin := calleeOf v.ok.addWin
  windows := (have h := Proof.MlKem.X86_64.nospMx_of (c := prims.windows) (by decide +kernel)
    ⟨0, by decide, Proof.MlDsa.X86_64.Arith.SmallF.windows_verified, h.1, h.2, by decide +kernel⟩ : Callee _ signStack prims.windows)
  smallTable := fun η hη => (have h := Proof.MlKem.X86_64.nospMx_of (c := prims.smallTable η) (by rcases hη with rfl | rfl <;> decide +kernel)
    ⟨0, by decide, Proof.MlDsa.X86_64.Arith.SmallF.smallTable_verified hη, h.1, h.2, by rcases hη with rfl | rfl <;> decide +kernel⟩ :
      Callee _ signStack (prims.smallTable η))
  rej8Ret := v.ok.rej8.retPub
  rej8Max := fun s t s' h e h1 k hk => by
    rw [v.ok.rej8.ret _ _ _ h e] at h1
    exact Proof.MlDsa.X86_64.Rej8.rej8Res_max h1 hk (by decide)
  ballRet := by exact (fun s₁ s₂ t₁ t₂ s₁' s₂' ⟨h₁, h₂, hp⟩ e₁ e₂ =>
    ⟨Proof.MlDsa.X86_64.Sample.sampleInBall_verified.2.1 s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂,
      show _ = _ by rw [sb_ret h₁ e₁, sb_ret h₂ e₂, (sb_pub s₁ s₂ hp).1, (sb_pub s₁ s₂ hp).2]⟩)
  ballMax := fun s t s' h e h1 => by
    rw [sb_ret h e] at h1
    by_cases hf : (VG.Proof.MlDsa.Sample.ballFold (VG.Proof.MlDsa.X86_64.Sample.tauOf s)
      (H (bytesAt s.mem (s.gpr .rdi) (s.gpr .rsi).toNat) 272)).2 = 256
    · rw [sampleInBall_mono (show 272 ≤ maxBounds.ball by decide) (VG.Proof.MlDsa.Sample.sampleInBall_some _ (by decide) hf)]; rfl
    · rw [ifn hf] at h1; exact absurd h1.symm one_ne_zero32
  hD := by decide
  hD' := by decide

/-- The primitives, with the polynomial arithmetic of `v`, called directly. -/
def prims_okWith (v : ArithImpl) : PrimsOk (primsWith v.code) signStack [] :=
  prims_okWithS v .scalar false [] fun _ _ _ h => Bool.noConfusion h

/-- The callees named for the parameter set's `ℓ` are those the slots hold. -/
theorem slotNames_ok (P : Prims) (ℓ : Nat) : SlotsOk P (slotNames P ℓ) := fun i hi hi' _ =>
  match i, hi, hi' with
  | 0, _, _ => rfl
  | 1, _, _ => rfl
  | 2, h, _ => absurd rfl h
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | 6, _, _ => rfl
  | 7, _, h => absurd rfl h
  | _ + 8, _, _ => rfl

/-- The primitives, with the polynomial arithmetic of `v`, called by their
addresses, which the slots hold for the parameter set's `ℓ`. -/
def prims_okWithV (v : ArithImpl) (Q : Proof.Sha3.X86_64.Permutation) (ℓ : Nat) :
    PrimsOk (primsWith v.code true Q.callee) signStack (slotNames (primsWith v.code true Q.callee) ℓ) :=
  prims_okWithS v Q true _ (slotNames_ok _ ℓ)

end VG.Proof.MlDsa.X86_64.Sign
