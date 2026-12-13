module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Pack.Encode
public import VerifiedGarbage.Impl.MlDsa.X86_64.Pack.Hint
public import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.Ball
public import VerifiedGarbage.Impl.MlDsa.X86_64.Verify.Verify
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Backend
public import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.CTStages
public import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.PrimsOk
public import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.Top
import VerifiedGarbage.Proof.MlDsa.X86_64.CalleeLit
import VerifiedGarbage.Proof.MlDsa.X86_64.Pack.HintUnpack
import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.BallCT
import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejNttShortCT
import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.CTCompute
import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.Correct
import VerifiedGarbage.Proof.MlKem.Mem


/-!
# ML-DSA verification on x86-64: `vg_mldsa44_verify`, `vg_mldsa65_verify`, `vg_mldsa87_verify`

For primitives `P` that meet their contracts (`PrimsOk`), `verify P p` meets
`verifyContract p` (`verify_verified`): it is correct (`verify_correct`) and
leaks only its inputs, which the contract makes public (`verify_ct`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Verify

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Verify
open VG.Proof.MlKem.X86_64
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlDsa.Verify (vHint vZ vCt)

theorem body_tr {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) :
    RelCT isa (RV p fun σ s => T p σ s ∧ s.gpr .r15 = flag True) (body P p) (RV p (T p)) := by
  unfold body
  refine RelCT.seq (hint_tr C hp) (ifOk_rel hp (fun _ _ h => h.1) ?_ ?_ (RelCT.seq (zs_tr C hp)
    (ifOk_rel hp (fun _ _ h => Iz.t h) ?_ ?_ (RelCT.seq (samples_tr C hp)
      (RelCT.mono (compute_tr C hp) ?_ fun _ _ h => h)))))
  · rintro x y ⟨σ₁, σ₂, _, _, pub, i₁, i₂⟩
    rw [S1.r15 i₁, S1.r15 i₂, pub.2.2.2.2.2.2.2.1]
  · intro σ s₀ s hv h₀ hP e hne
    have t₀ := h₀.1
    unfold S1 at h₀
    obtain ⟨_, hm⟩ := h₀
    split at hm
    · rename_i h hh
      obtain ⟨h15, hH⟩ := hm
      obtain ⟨_, _, kh, _⟩ := parChk p hp
      exact ⟨h, hh, t₀.step hp hv hP (tChk_nil p hp), (t₀.lay hp hv).keepHint hP kh hH,
        fun _ h => absurd h (Nat.not_lt_zero _), by rw [e, h15]; exact flag_congr (by simp)⟩
    · exact absurd (by rw [hm]; rfl) hne
  · rintro x y ⟨σ₁, σ₂, _, _, pub, ⟨_, _, hx⟩, ⟨_, _, hy⟩⟩
    rw [hx.r15, hy.r15, pub.2.2.2.2.2.2.2.1]
  · rintro σ s₀ s hv ⟨h, hh, hs⟩ hP e hne
    have hn := flag_ne (by rw [← hs.r15]; exact hne)
    exact ⟨h, ⟨hh, hn⟩, hs.flag hp hv (Nat.le_refl _) hP e, by rw [e, hs.r15]; exact flag_congr (iff_true_intro hn)⟩
  · rintro x y ⟨σ₁, σ₂, v₁, v₂, pub, ⟨h₁, _, hx⟩, ⟨h₂, _, hy⟩⟩
    obtain ⟨q₁, e₁, _, _⟩ := hx.ok
    obtain ⟨q₂, e₂, _, _⟩ := hy.ok
    exact ⟨σ₁, σ₂, v₁, v₂, pub, ⟨h₁, _, q₁, _, hx.toSC e₁⟩, ⟨h₂, _, q₂, _, hy.toSC e₂⟩⟩

theorem verify_ct {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) :
    ConstantTime isa (verifyK p).pre (verifyK p).pub (verify P p) := by
  unfold verify
  exact relStart (RelCT.seq (relInv (I' := fun σ s => T p σ s ∧ s.gpr .r15 = flag True)
    (fun σ s hv hs => by subst hs; exact pro_ok hp hv) pro_tr) (RelCT.seq (body_tr C hp) epi_tr))

end VG.Proof.MlDsa.X86_64.Verify

end

/-!
# ML-DSA verification on x86-64: the primitives it calls

The x86-64 implementations of the primitives (`prims`) meet their contracts
with at most 16 bytes of stack, never write the stack pointer or load MXCSR,
and call at most two deep, with any implementation `v` of the polynomial
arithmetic and any Keccak-f[1600] permutation `Q` (`prims_okWith`), so
`verify (primsWith v.code Q.callee) p` meets `verifyContract p`.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Verify

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Verify
open VG.Impl.MlDsa.X86_64
open VG.Proof.MlDsa.X86_64 (FnOk ArithImpl)

/-- The x86-64 implementations of the primitives. -/
def prims : Prims where
  ntt := Arith.ntt
  invNtt := Arith.nttInv
  dot5 := Arith.dotSse2 5
  dot6 := Arith.dotSse2 6
  dot8 := Arith.dotSse2 8
  sub := Arith.sub
  ball := Sample.sampleInBall
  useHintPack := Round.W1.useHintPack false
  bitUnpack := Pack.bitUnpack
  unpackT1 := Pack.unpackT1
  hintUnpack := Pack.hintBitUnpack
  normLt := Round.normLt
  rej8 := Sample.Rej8.rej8 none

/-- The primitives, with the polynomial arithmetic of `B` and the sponge's
functions over the Keccak-f[1600] permutation `K`. -/
def primsWith (B : Arith.Backend) (K : Impl.Sha3.X86_64.Stream.Callee := .scalar) : Prims :=
  { prims with
    ntt := B.ntt
    invNtt := B.invNtt
    dot5 := B.dot5
    dot6 := B.dot6
    dot8 := B.dot8
    sub := B.sub
    normLt := B.normLt
    useHintPack := B.useHintPack
    bitUnpack := B.bitUnpack
    unpackT1 := B.unpackT1
    rej8 := B.rej8
    sfx := B.sfx
    asfx := B.asfx
    nsfx := B.nsfx
    montgomery := B.montgomery
    absorb := Impl.Sha3.X86_64.Stream.absorbWith K
    pad := Impl.Sha3.X86_64.Stream.padWith K
    squeeze := Impl.Sha3.X86_64.Stream.squeezeWith K
    ksfx := K.suffix }

/-- A function of the polynomial arithmetic satisfies what the proofs of verification need of it. -/
theorem calleeOf {sig : Sig} {pre : Curry (sig.words X86_64.abi.ptrBits) (Mem → Prop)}
    {post : sig.Post X86_64.abi.ptrBits} {wa : Bool} {c : Prog isa}
    (h : FnOk (fun S => sig.contract X86_64.abi pre post wa S none) c) :
    CalleeOk c (sig.contract X86_64.abi pre post wa 16 none) :=
  CalleeOk.of_verified h.ver (by decide) ⟨h.nosp, h.mx⟩ (Nat.le_succ_of_le h.depth) h.ctl h.sp

theorem prims_okWith (v : ArithImpl) (Q : Proof.Sha3.X86_64.Permutation := .scalar) :
    PrimsOk (primsWith v.code Q.callee) where
  ntt := by
    have h := v.ok.ntt
    unfold Proof.MlDsa.nttContract Proof.MlDsa.inPlaceContract at h ⊢
    exact calleeOf h
  invNtt := by
    have h := v.ok.invNtt
    unfold Proof.MlDsa.Arith.Representation.inverseContract Proof.MlDsa.inPlaceContract at h ⊢
    exact calleeOf h
  dot c hc := calleeOf (v.ok.dotV c hc)
  sub := calleeOf v.ok.sub
  ball := (CalleeOk.of_verified Proof.MlDsa.X86_64.Sample.sampleInBall_verified (by decide)
    (Proof.MlKem.X86_64.nospMx_of (by lit_decide)) (by lit_decide) (by lit_decide)
    (Code.all_of_spTest (by lit_decide)) :
    CalleeOk prims.ball _)
  useHintPack := calleeOf v.ok.useHintPack
  bitUnpack := calleeOf v.ok.bitUnpack
  unpackT1 := calleeOf v.ok.unpackT1
  hintUnpack := (CalleeOk.of_verified Proof.MlDsa.X86_64.Pack.hintBitUnpack_verified (by decide)
    (Proof.MlKem.X86_64.nospMx_of (by lit_decide)) (by lit_decide) (by lit_decide)
    (Code.all_of_spTest (by lit_decide)) :
    CalleeOk prims.hintUnpack _)
  normLt := calleeOf v.ok.normLt
  rej8 := ⟨v.ok.rej8.ver.1, v.ok.rej8.ver.2.1, v.ok.rej8.nosp, v.ok.rej8.mx, v.ok.rej8.depth, v.ok.rej8.ctl, v.ok.rej8.sp⟩
  rej8Ret := v.ok.rej8.retPub
  keccak := .of_permutation Q rfl rfl rfl

end VG.Proof.MlDsa.X86_64.Verify
