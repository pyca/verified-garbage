module

public import VerifiedGarbage.Proof.MlDsa.X86_64.Message.SignFn
public import VerifiedGarbage.Proof.MlDsa.X86_64.Message.SignPre
public import VerifiedGarbage.Proof.MlDsa.X86_64.Message.VerifyCall
public import VerifiedGarbage.Proof.MlDsa.X86_64.Message.VerifyVerified
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.Inv
public import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.Encoded
public import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.Instrs
public import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.Prims
public import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.PrimsOk
public import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.Top
public import VerifiedGarbage.Spec.MlDsa.MatrixKey
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.X86_64.CallFrame
import VerifiedGarbage.Proof.Framework.X86_64.Depth
import VerifiedGarbage.Proof.Framework.X86_64.ForwardRegs
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
import VerifiedGarbage.Proof.MlDsa.Verify.Bounds
import VerifiedGarbage.Proof.MlDsa.X86_64.Message.SignCall
import VerifiedGarbage.Proof.MlDsa.X86_64.Message.SignVerified
import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.BlockTr
import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.Verified
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.X86_64.KCall
import VerifiedGarbage.Proof.MlKem.X86_64.Rel
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Sha3.X86_64.Instances


/-!
# ML-DSA on x86-64, `verify_message_cached`: the verification functions on `μ` it calls

Untrusted: everything here is checked by Lean. `vg_mldsa*_verify`, with any
implementation `v` of the polynomial arithmetic, is a function
`verify_message_cached` can call (`verifyFn`): its proofs give its contract, it
never writes `rsp`, and its calls nest at most four deep, which, as whether
it writes `rsp`, is checked on the code with its primitives empty
(`verify_same`), given that theirs nest at most three deep.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Message

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Message
open VG.Proof.MlDsa.Message
open VG.Proof.MlDsa.X86_64 (Comp Same Same.ok ArithImpl)
open VG.Impl.MlDsa.X86_64.Verify (Prims callAt seqR ifOk sampled hint zOne samples dot dotAt keyRow row batch absorbFrom
  finish rest compute)
open VG.Proof.MlDsa.X86_64.Verify (P0 P0_dot dot_any PrimsOk primsWith prims_okWith verify_correct verify_ct)
open VG.Impl.MlDsa (KeyForm)
open VG.Impl.MlDsa.X86_64 (flagAt)
open VG.Spec.MlDsa

/-- `mc` holds of every primitive of `P`. -/
structure PrimsM (mc : Prog isa → Bool) (P : Prims) : Prop where
  ntt : mc P.ntt = true
  invNtt : mc P.invNtt = true
  dot : ∀ c, mc (P.dot c) = true
  sub : mc P.sub = true
  ball : mc P.ball = true
  useHintPack : mc P.useHintPack = true
  bitUnpack : mc P.bitUnpack = true
  unpackT1 : mc P.unpackT1 = true
  hintUnpack : mc P.hintUnpack = true
  normLt : mc P.normLt = true
  rej8 : mc P.rej8 = true
  rej7 : mc P.rej7 = true
  absorb : mc P.absorb = true
  pad : mc P.pad = true
  squeeze : mc P.squeeze = true

section
variable {m mc : Prog isa → Bool} (hm : Comp m mc)
include hm

theorem Same.callAt {c : Prog isa} (hc : mc c = true) (n n' : String) (as : List (Reg × Impl.MlDsa.X86_64.Verify.Arg)) :
    Same m (callAt n c as) (callAt n' (.block []) as) :=
  Same.seq hm rfl (Same.call hm hc n n')

theorem Same.ifOk {c c' : Prog isa} (h : Same m c c') : Same m (ifOk c) (ifOk c') :=
  Same.seq hm rfl (Same.ite hm h rfl)

theorem Same.sampled {c c' : Prog isa} (h : Same m c c') (a : Impl.MlDsa.X86_64.Verify.Ptr) :
    Same m (sampled c a) (sampled c' a) :=
  Same.seq hm h rfl

variable {P : Prims} (hP : PrimsM mc P) (p : Params)
include hP

theorem verify_same : Same m (Impl.MlDsa.X86_64.Verify.verify P p) (Impl.MlDsa.X86_64.Verify.verify P0 p) := by
  have dot : ∀ r, Same m (dot P p r) (dot P0 p r) := fun r => by
    unfold dot dotAt; rw [P0_dot]; exact Same.callAt hm (hP.dot _) _ _ _
  have keyRow : ∀ i r, Same m (keyRow P p i r) (keyRow P0 p i r) := fun i r => by
    unfold keyRow
    refine Same.seq hm rfl (Same.ite hm ?_ (Same.seq hm (Same.seq hm (Same.callAt hm hP.unpackT1 _ _ _)
      (Same.callAt hm hP.ntt _ _ _)) (dot i)))
    unfold dotAt; rw [P0_dot]; exact Same.callAt hm (hP.dot _) _ _ _
  have row : ∀ i r, Same m (row P p i r) (row P0 p i r) := fun i r =>
    Same.seq hm (keyRow i r) (Same.seq hm (Same.callAt hm hP.invNtt _ _ _) (Same.callAt hm hP.useHintPack _ _ _))
  have samples : Same m (samples P p) (samples P0 p) :=
    Same.seq hm rfl (Same.sampled hm (Same.callAt hm hP.ball _ _ _) _)
  have batch : ∀ r e d b, Same m (batch P p r e d b) (batch P0 p r e d b) := fun _ _ _ b =>
    Same.seq hm rfl (Same.ite hm rfl (match b with
      | none => Same.seq hm rfl (Same.seq hm (Same.callAt hm hP.rej8 _ _ _) rfl)
      | some _ => Same.seq hm rfl (Same.seq hm (Same.callAt hm hP.rej7 _ _ _) rfl)))
  have finish : ∀ d, Same m (finish P p d) (finish P0 p d) := fun d => by
    have h : ∀ d', Same m (absorbFrom P p d') (absorbFrom P0 p d') := fun _ => Same.callAt hm hP.absorb _ _ _
    refine Same.seq hm ?_ (Same.seq hm (Same.callAt hm hP.pad _ _ _)
      (Same.seq hm (Same.callAt hm hP.squeeze _ _ _) rfl))
    unfold Impl.MlDsa.X86_64.Verify.absorbRest
    split
    · exact h 0
    · exact Same.seq hm rfl (Same.ite hm (h 0) (h d))
  have rest : ∀ bs r d, Same m (rest P p Impl.MlDsa.X86_64.Verify.direct bs r d)
      (rest P0 p Impl.MlDsa.X86_64.Verify.direct bs r d) := fun bs => by
    induction bs with
    | nil => exact fun _ d => finish d
    | cons b bs ih =>
      exact fun _ _ => Same.seq hm (batch _ _ _ _)
        (Same.seq hm (Same.seqRV hm (fun _ => row _ _) _ _) (Same.seq hm rfl (ih _ _)))
  have compute : Same m (compute P p) (compute P0 p) :=
    Same.seq hm (Same.seqRV hm (fun _ => Same.callAt hm hP.ntt _ _ _) _ _) (Same.seq hm
      (Same.seq hm rfl (Same.seq hm (Same.callAt hm hP.sub _ _ _) (Same.callAt hm hP.ntt _ _ _)))
        (Same.seq hm rfl (rest _ _ _)))
  have zOne : ∀ i, Same m (zOne P p i) (zOne P0 p i) := fun _ =>
    Same.seq hm (Same.callAt hm hP.bitUnpack _ _ _) (Same.seq hm (Same.callAt hm hP.normLt _ _ _) rfl)
  exact Same.seq hm rfl (Same.seq hm (Same.seq hm (Same.seq hm (Same.callAt hm hP.hintUnpack _ _ _) rfl)
    (Same.ifOk hm (Same.seq hm (Same.seqRV hm zOne _ _) (Same.ifOk hm (Same.seq hm samples compute))))) rfl)

end

theorem verify0_noSp {p : Params} (h3 : Sign.Ok3 p) : noSpB (Impl.MlDsa.X86_64.Verify.verify P0 p) = true := by
  rcases h3 with rfl | rfl | rfl <;> decide +kernel

theorem verify0_depth {p : Params} (h3 : Sign.Ok3 p) :
    decide ((Impl.MlDsa.X86_64.Verify.verify P0 p).depth ≤ 4) = true := by
  rcases h3 with rfl | rfl | rfl <;> decide +kernel

/-- `mc` of the sponge's functions, from their contracts' facts. -/
theorem keccak_m {P : Prims} (hK : Verify.KeccakOk P) {mc : Prog isa → Bool}
    (h : ∀ {c : Prog isa}, NoSp c → c.depth ≤ 3 → mc c = true) :
    mc P.absorb = true ∧ mc P.pad = true ∧ mc P.squeeze = true :=
  ⟨h hK.absorb.nosp (Nat.le_trans hK.absorb.depth (by decide)),
    h hK.pad.nosp (Nat.le_trans hK.pad.depth (by decide)),
    h hK.squeeze.nosp (Nat.le_trans hK.squeeze.depth (by decide))⟩

/-- `mc` of every primitive, from what `PrimsOk` says of it. -/
theorem primsM_of {P : Prims} (C : PrimsOk P) {mc : Prog isa → Bool}
    (h : ∀ {c : Prog isa}, NoSp c → c.depth ≤ 3 → mc c = true) : PrimsM mc P :=
  ⟨h C.ntt.nosp C.ntt.depth, h C.invNtt.nosp C.invNtt.depth,
    dot_any (q := fun c => mc c = true) fun c hc => h (C.dot c hc).nosp (C.dot c hc).depth, h C.sub.nosp C.sub.depth,
    h C.ball.nosp C.ball.depth, h C.useHintPack.nosp C.useHintPack.depth,
    h C.bitUnpack.nosp C.bitUnpack.depth, h C.unpackT1.nosp C.unpackT1.depth,
    h C.hintUnpack.nosp C.hintUnpack.depth, h C.normLt.nosp C.normLt.depth, h C.rej8.nosp C.rej8.depth,
    h C.rej7.nosp C.rej7.depth,
    (keccak_m C.keccak h).1, (keccak_m C.keccak h).2.1, (keccak_m C.keccak h).2.2⟩

/-- `vg_mldsa*_verify`, over any verified primitives `P`. -/
theorem verifyFnOf {P : Impl.MlDsa.X86_64.Verify.Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) :
    VerifyFn p (Impl.MlDsa.X86_64.Verify.verify P p) := by
  have h3 := ok3_of hp
  have hp' : p ∈ Verify.params := hp
  exact ⟨fun s => verify_correct C hp' s, verify_ct C hp',
    noSp_of (Same.ok (verify_same (Comp.all _) (primsM_of C fun h _ => noSpB_of h) p) (verify0_noSp h3)),
    of_decide_eq_true (Same.ok (verify_same (depthCompN 3) (primsM_of C fun _ h => decide_eq_true h) p)
      (verify0_depth h3))⟩

/-- `vg_mldsa*_verify`, with the polynomial arithmetic of `v` and the
Keccak-f[1600] permutation `Q`. -/
theorem verifyFn (v : ArithImpl) (Q : Proof.Sha3.X86_64.Permutation) {p : Params} (hp : p ∈ params) :
    VerifyFn p (Impl.MlDsa.X86_64.Verify.verify (primsWith v.code Q.callee) p) :=
  verifyFnOf (prims_okWith v Q) hp

theorem verifyMessage_spSafe {S : Sponge} (hK : SpOk S) {p : Params} {n : String} {c : Prog isa} (hc : c.all (fun i => !isa.writesSp i) = true)
    (key : KeyForm) : (Impl.MlDsa.X86_64.Message.verifyMessageCached S n c p key).all (fun i => !isa.writesSp i) = true := by
  generalize hq : (fun i => !isa.writesSp i) = q at hc ⊢
  have ha : S.absorb.all q = true := hq ▸ hK.spSafe.1
  have hp' : S.pad.all q = true := hq ▸ hK.spSafe.2.1
  have hs : S.squeeze.all q = true := hq ▸ hK.spSafe.2.2
  have hsa : ∀ as, (setArgs as).all q = true := fun as => hq ▸ setArgs_wsp as
  have hfl : ∀ len, (flagAt .r8 .rdi len key).all q = true := fun len => hq ▸ flagAt_wsp (by decide) len key
  have hmv : ∀ a, (Arg.mov .rdi a).all q = true := fun a => hq ▸ arg_wsp .rdi (by decide) a
  have hcf : ∀ n, (Impl.MlDsa.X86_64.callFlag .r8 key n c).all q = true :=
    fun n => callFlag_all (by subst hq; rfl) (by subst hq; rfl) hc key
  simp only [Impl.MlDsa.X86_64.Message.verifyMessageCached, Impl.MlDsa.X86_64.Message.top,
    Impl.MlDsa.X86_64.Message.muHash, Impl.MlDsa.X86_64.Message.zeroSt,
    Impl.MlDsa.X86_64.Message.kabs, Impl.MlDsa.X86_64.Message.kpad, Impl.MlDsa.X86_64.Message.ksqz,
    Impl.MlDsa.X86_64.Message.callA, Impl.MlDsa.X86_64.Message.callK, Code.all, hcf, ha, hp', hs, hsa,
    hmv, hfl, Bool.and_true, Bool.true_and]
  subst hq
  decide

/-! ## `vg_mldsa*_verify` and `vg_mldsa*_verify_prepared_matrix`: the entries of the two forms of a key -/

theorem verifyEntry_verifiedOf {P : Impl.MlDsa.X86_64.Verify.Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params)
    (n : String) :
    Verified X86_64.target (Impl.MlDsa.X86_64.Verify.entry n (Impl.MlDsa.X86_64.Verify.verify P p) .encoded p)
      (verifyContract p X86_64.abi 40) :=
  have hV := verifyFnOf C hp
  have hK : Verify.KernelFn p (Impl.MlDsa.X86_64.Verify.verify P p) :=
    ⟨hV.ok, hV.ct, hV.nosp, hV.depth⟩
  Verified.of_correct (Verify.entry_correct (k := .encoded) hK) (Verify.entry_ct (k := .encoded) hK) (Verify.verify_implies hp)

theorem verifyMatrixEntry_verifiedOf {P : Impl.MlDsa.X86_64.Verify.Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params)
    (n : String) :
    Verified X86_64.target (Impl.MlDsa.X86_64.Verify.entry n (Impl.MlDsa.X86_64.Verify.verify P p) .matrix p)
      (matrixVerifyContract p X86_64.abi 40) :=
  have hV := verifyFnOf C hp
  have hK : Verify.KernelFn p (Impl.MlDsa.X86_64.Verify.verify P p) :=
    ⟨hV.ok, hV.ct, hV.nosp, hV.depth⟩
  Verified.of_correct (Verify.entry_correct (k := .matrix) hK) (Verify.entry_ct (k := .matrix) hK)
    (Verify.matrixVerify_implies hp)

theorem verifyEntry_spSafe {p : Params} {n : String} {c : Prog isa} (hc : c.all (fun i => !isa.writesSp i) = true)
    (key : KeyForm) : (Impl.MlDsa.X86_64.Verify.entry n c key p).all (fun i => !isa.writesSp i) = true := by
  simp only [Impl.MlDsa.X86_64.Verify.entry, Code.all, callFlag_all (d := .r8) rfl rfl hc key, Bool.and_true]
  cases key <;> rfl

end VG.Proof.MlDsa.X86_64.Message
