module

public import VerifiedGarbage.Proof.MlDsa.X86_64.Message.SignFn
public import VerifiedGarbage.Proof.MlDsa.X86_64.Message.SignPre
public import VerifiedGarbage.Proof.MlDsa.X86_64.Message.VerifyCall
public import VerifiedGarbage.Proof.MlDsa.X86_64.Message.VerifyVerified
public import VerifiedGarbage.Proof.MlDsa.X86_64.PreparedKey.Prepare
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.Inv
public import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.Encoded
public import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.Instrs
public import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.Prims
public import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.PrimsOk
public import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.Top
public import VerifiedGarbage.Spec.MlDsa.PreparedKey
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
open VG.Impl.MlDsa.X86_64.Verify (Prims callAt seqR ifOk sampled hint zOne aOct samples dot dotAt row compute)
open VG.Proof.MlDsa.X86_64.Verify (P0 P0_dot dot_any PrimsOk primsWith prims_okWith verify_correct verify_ct)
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
  have row : ∀ r, Same m (row P p r) (row P0 p r) := fun r =>
    Same.seq hm (Same.seq hm rfl (Same.ite hm rfl
      (Same.seq hm (Same.callAt hm hP.unpackT1 _ _ _) (Same.callAt hm hP.ntt _ _ _))))
      (Same.seq hm (dot r) (Same.seq hm (Same.callAt hm hP.invNtt _ _ _)
        (Same.callAt hm hP.useHintPack _ _ _)))
  have aOct : ∀ e, Same m (aOct P p e) (aOct P0 p e) := fun _ =>
    Same.seq hm rfl (Same.seq hm (Same.callAt hm hP.rej8 _ _ _) rfl)
  have samples : Same m (samples P p) (samples P0 p) :=
    Same.seq hm rfl (Same.seq hm (Same.seqRV hm (fun g => aOct (8 * g)) _ _) (Same.seq hm (Same.seqRV hm (fun _ => aOct _) _ _)
      (Same.sampled hm (Same.callAt hm hP.ball _ _ _) _)))
  have compute : Same m (compute P p) (compute P0 p) :=
    Same.seq hm (Same.seqRV hm (fun _ => Same.callAt hm hP.ntt _ _ _) _ _) (Same.seq hm (Same.callAt hm hP.ntt _ _ _)
      (Same.seq hm (Same.seq hm rfl (Same.callAt hm hP.sub _ _ _))
        (Same.seq hm (Same.seqRV hm row _ _)
          (Same.seq hm (Same.seq hm rfl (Same.seq hm (Same.callAt hm hP.absorb _ _ _)
            (Same.seq hm (Same.callAt hm hP.absorb _ _ _) (Same.seq hm (Same.callAt hm hP.pad _ _ _)
              (Same.callAt hm hP.squeeze _ _ _))))) rfl))))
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
    (keccak_m C.keccak h).1, (keccak_m C.keccak h).2.1, (keccak_m C.keccak h).2.2⟩

/-- `vg_mldsa*_verify`, over any verified primitives `P`. -/
theorem verifyFnOf {P : Impl.MlDsa.X86_64.Verify.Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) :
    VerifyFn p (Impl.MlDsa.X86_64.Verify.verify P p) := by
  have h3 := ok3_of hp
  have hp' : p ∈ Verify.params := hp
  exact ⟨verify_correct C hp', verify_ct C hp',
    noSp_of (Same.ok (verify_same (Comp.all _) (primsM_of C fun h _ => noSpB_of h) p) (verify0_noSp h3)),
    of_decide_eq_true (Same.ok (verify_same (depthCompN 3) (primsM_of C fun _ h => decide_eq_true h) p)
      (verify0_depth h3))⟩

/-- `vg_mldsa*_verify`, with the polynomial arithmetic of `v` and the
Keccak-f[1600] permutation `Q`. -/
theorem verifyFn (v : ArithImpl) (Q : Proof.Sha3.X86_64.Permutation) {p : Params} (hp : p ∈ params) :
    VerifyFn p (Impl.MlDsa.X86_64.Verify.verify (primsWith v.code Q.callee) p) :=
  verifyFnOf (prims_okWith v Q) hp

theorem verifyMessage_spSafe {p : Params} {n : String} {c : Prog isa} (hc : c.all (fun i => !isa.writesSp i) = true)
    (flag : Nat) : (Impl.MlDsa.X86_64.Message.verifyMessageCached n c p flag).all (fun i => !isa.writesSp i) = true := by
  generalize hq : (fun i => !isa.writesSp i) = q at hc ⊢
  have ha : Impl.Sha3.X86_64.Stream.absorb.all q = true := hq ▸ kabs_spSafe
  have hp' : Impl.Sha3.X86_64.Stream.pad.all q = true := hq ▸ kpad_spSafe
  have hs : Impl.Sha3.X86_64.Stream.squeeze.all q = true := hq ▸ ksqz_spSafe
  have hsa : ∀ as, (setArgs as).all q = true := fun as => hq ▸ setArgs_wsp as
  have hmv : ∀ a, (Arg.mov .rdi a).all q = true := fun a => hq ▸ arg_wsp .rdi (by decide) a
  simp only [Impl.MlDsa.X86_64.Message.verifyMessageCached, Impl.MlDsa.X86_64.Message.top,
    Impl.MlDsa.X86_64.Message.muHash, Impl.MlDsa.X86_64.Message.zeroSt,
    Impl.MlDsa.X86_64.Message.kabs, Impl.MlDsa.X86_64.Message.kpad, Impl.MlDsa.X86_64.Message.ksqz,
    Impl.MlDsa.X86_64.Message.callA, Code.all, hc, ha, hp', hs, hsa, hmv, Bool.and_true, Bool.true_and]
  subst hq
  decide

/-! ## `vg_mldsa*_verify`: the entry of an encoded key -/

theorem verifyEntry_verifiedOf {P : Impl.MlDsa.X86_64.Verify.Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params)
    (n : String) :
    Verified X86_64.target (Impl.MlDsa.X86_64.Verify.entry n (Impl.MlDsa.X86_64.Verify.verify P p) 0)
      (verifyContract p X86_64.abi 40) :=
  have hV := verifyFnOf C hp
  have hK : Verify.KernelFn p (Impl.MlDsa.X86_64.Verify.verify P p) :=
    ⟨hV.ok, hV.ct, hV.nosp, hV.depth⟩
  Verified.of_correct (Verify.entry0_correct hK) (Verify.entry0_ct hK) (Verify.verify_implies0 hp)

theorem verifyEntry_verified (v : ArithImpl) (Q : Proof.Sha3.X86_64.Permutation) {p : Params} (hp : p ∈ params)
    (n : String) :
    Verified X86_64.target
      (Impl.MlDsa.X86_64.Verify.entry n (Impl.MlDsa.X86_64.Verify.verify (primsWith v.code Q.callee) p) 0)
      (verifyContract p X86_64.abi 40) :=
  verifyEntry_verifiedOf (prims_okWith v Q) hp n

theorem verifyEntry_spSafe {n : String} {c : Prog isa} (hc : c.all (fun i => !isa.writesSp i) = true)
    (flag : Nat) : (Impl.MlDsa.X86_64.Verify.entry n c flag).all (fun i => !isa.writesSp i) = true := by
  simp only [Impl.MlDsa.X86_64.Verify.entry, Code.all, hc, Bool.and_true]
  rfl

end VG.Proof.MlDsa.X86_64.Message

end

/-!
# ML-DSA on x86-64: states holding prepared keys

Untrusted: everything here is checked by Lean. The preconditions of
`preparedSignMessageContract` and `preparedVerifyMessageContract` can be
satisfied: by a state whose memory holds, at `0x1000`, the key that the
verified `prepareSecret` or `preparePublic` (with any primitives meeting their
contracts) writes there, and the other arguments around it.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Message

open VG VG.X86_64
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.MlDsa.X86_64.Verify (Prims)
open VG.Proof.MlDsa.X86_64.Verify (params PrimsOk)
open VG.Proof.MlDsa.X86_64.Verify.Prepare (PPre preparePublic_correct prepareSecret_correct)

/-- The state from which `prepare` writes a prepared key to `0x1000`. -/
def runSat (len size : Nat) : State where
  gpr r := match r with
    | .rdi => 0x200000 | .rsi => 0x1000 | .rdx => 0x300000 | .rsp => 0x400000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x200000, len⟩]
  wr := [⟨0x1000, size⟩, ⟨0x300000, 1024⟩]

theorem runSat_pre {len size : Nat} (hl : len < 0x10000) (hs : size < 0x10000) : PPre len size (runSat len size) := by
  refine ⟨show 32 ≤ (0x400000 : BitVec 64).toNat by decide, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | (intro a h₁ h₂; simp only [Region.Contains, runSat] at h₁ h₂; bv_omega)
    | (simp only [runSat, BitVec.reduceToNat]; omega_arith)

/-- Memory equal to `m` but in `[lo, hi)`. -/
def patch (m : Mem) (lo hi : Nat) (f : Addr → Byte) : Mem := fun a =>
  if lo ≤ a.toNat ∧ a.toNat < hi then f a else m a

theorem patch_bytes {m : Mem} {lo hi : Nat} {f : Addr → Byte} {a : Addr} {len : Nat}
    (h : a.toNat + len ≤ lo) (hlo : lo ≤ 2 ^ 64) : bytesAt (patch m lo hi f) a len = bytesAt m a len := by
  apply Proof.MlKem.bytesAt_congr
  intro i hi'
  have he : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [h, hlo, hi'] : i < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega_using [h, hlo, hi'])
  simp only [patch, he]
  exact ite_eq_right_iff.mpr fun h' => absurd h'.1 (by omega_using [h, hi'])

theorem patch_readW {m : Mem} {lo hi : Nat} {f : Addr → Byte} {a : Addr} (h₁ : lo ≤ a.toNat) (h₂ : a.toNat + 8 ≤ hi)
    (h₃ : a.toNat + 8 < 2 ^ 64) : (patch m lo hi f).readW a 64 = Mem.readW f a 64 :=
  Mem.readW_congr fun i hi' => by
    have hi8 : i < 8 := hi'
    have he : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hi'] : i < 2 ^ 64)]
      exact Nat.mod_eq_of_lt (by omega_using [h₃, hi'])
    simp only [patch, he]
    have hc : lo ≤ a.toNat + i ∧ a.toNat + i < hi := by omega_using [h₁, h₂, hi']
    simp only [hc, and_self, ↓reduceIte]

theorem patch_readW' {m : Mem} {lo hi : Nat} {f : Addr → Byte} {a : Addr} (h : a.toNat + 8 ≤ lo ∨ hi ≤ a.toNat)
    (h₃ : a.toNat + 8 < 2 ^ 64) : (patch m lo hi f).readW a 64 = m.readW a 64 :=
  Mem.readW_congr fun i hi' => by
    have hi8 : i < 8 := hi'
    have he : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hi'] : i < 2 ^ 64)]
      exact Nat.mod_eq_of_lt (by omega_using [h₃, hi'])
    simp only [patch, he]
    exact ite_eq_right_iff.mpr fun h' => absurd h' (by omega_using [h, hi'])

/-! ## Signing -/

/-- The stack arguments `sig = 0xB000` and `scratch = 0x10000`. -/
def sStk (a : Addr) : Byte := if a = 0x80009 then 0xB0 else if a = 0x80012 then 0x01 else 0

def signPSat (p : Params) (m : Mem) : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0xA000 | .rcx => 0xA100 | .r9 => 0xA200 | .rsp => 0x80000
    | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := patch m 0x80008 0x80018 sStk
  rd := [⟨0x1000, preparedSecretKeyBytes p⟩, ⟨0xA000, 0⟩, ⟨0xA100, 0⟩, ⟨0xA200, 32⟩, ⟨0x80008, 16⟩]
  wr := [⟨0xB000, p.sigLen⟩, ⟨0x10000, mScrLen p⟩]

/-- With the stack of the frame that saves `rbp` and copies the stack arguments. -/
theorem signPrepared_satA {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) :
    ∃ s, (preparedSignMessageContract p X86_64.abi 304).pre s := by
  have hsz : p.skLen < 0x10000 ∧ preparedSecretKeyBytes p < 0x7000 := by
    simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  obtain ⟨_, s', _, _, _, hk⟩ := prepareSecret_correct C hp _ (runSat_pre hsz.1 (by omega_using [hsz]))
  have hk' : PreparedSecretKey p (signPSat p s'.mem).mem 0x1000 :=
    Sign.prepared_congr (patch_bytes (by simp only [BitVec.reduceToNat]; omega_using [hsz]) (by decide)) hk
  refine ⟨signPSat p s'.mem, ?_⟩
  have a0 : stackArg (signPSat p s'.mem) 0 = 0xB000 := by
    rw [stackArg, show stackArgAddr (signPSat p s'.mem) 0 = 0x80008 from rfl]
    exact (patch_readW (by decide) (by decide) (by decide)).trans (by decide)
  have a1 : stackArg (signPSat p s'.mem) 1 = 0x10000 := by
    rw [stackArg, show stackArgAddr (signPSat p s'.mem) 1 = 0x80010 from rfl]
    exact (patch_readW (by decide) (by decide) (by decide)).trans (by decide)
  have b0 : stackArgAddr (signPSat p s'.mem) 0 = 0x80008 := rfl
  simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;>
    sig_pre [preparedSignMessageContract, preparedSignMessageSig, X86_64.abi, X86_64.argRegs,
      List.range, List.range.loop] <;> sig_and_intros <;> (try simp only [a0, a1, b0])
  all_goals first
    | exact hk'
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)

theorem signPrepared_sat {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) :
    ∃ s, (preparedSignMessageContract p X86_64.abi 272).pre s :=
  (signPrepared_satA C hp).imp fun _ =>
    Sig.contract_pre_stack (sig := preparedSignMessageSig p) (by show 6 ≤ 8; decide) (by decide)

/-! ## Verification -/

/-- `tr = H(pk, 64)` of the key at `0x1000` of `m`, at `0x8000`. -/
def trBytes (p : Params) (m : Mem) (a : Addr) : Byte := (pkTr (bytesAt m 0x1000 p.pkLen)).getD (a.toNat - 0x8000) 0

def verifyPSat (p : Params) (m : Mem) : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x6000 | .rcx => 0x6100 | .r9 => 0x6200 | .rsp => 0x80000
    | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := patch (patch m 0x80008 0x80018 stkMem) 0x8000 0x8040 (trBytes p m)
  rd := [⟨0x1000, preparedPublicKeyBytes p⟩, ⟨0x6000, 0⟩, ⟨0x6100, 0⟩, ⟨0x6200, p.sigLen⟩, ⟨0x8000, 64⟩,
    ⟨0x80008, 16⟩]
  wr := [⟨0x10000, mScrLen p⟩]

theorem verifyPSat_tr {p : Params} {m : Mem} (hp : preparedPublicKeyBytes p < 0x7000) :
    bytesAt (verifyPSat p m).mem 0x8000 64 = pkTr (bytesAt (verifyPSat p m).mem 0x1000 p.pkLen) := by
  have hpk : p.pkLen ≤ preparedPublicKeyBytes p := by unfold preparedPublicKeyBytes; omega_using []
  have hk : bytesAt (verifyPSat p m).mem 0x1000 p.pkLen = bytesAt m 0x1000 p.pkLen := by
    rw [show (verifyPSat p m).mem = patch (patch m 0x80008 0x80018 stkMem) 0x8000 0x8040 (trBytes p m) from rfl,
      patch_bytes (by simp only [BitVec.reduceToNat]; omega_using [hp, hpk]) (by decide),
      patch_bytes (by simp only [BitVec.reduceToNat]; omega_using [hp, hpk]) (by decide)]
  rw [hk]
  have hl : (pkTr (bytesAt m 0x1000 p.pkLen)).length = 64 := Proof.MlDsa.Verify.H_length _ _
  apply Proof.MlKem.bytesAt_eq hl
  intro i hi
  have he : ((0x8000 : Addr) + BitVec.ofNat 64 i).toNat = 0x8000 + i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
    omega_using [hi]
  simp only [verifyPSat, patch, trBytes, he, show 0x8000 ≤ 0x8000 + i ∧ 0x8000 + i < 0x8040 by omega_using [hi], and_self,
    ↓reduceIte, Nat.add_sub_cancel_left]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega_using [hl, hi]), Option.getD_some]

/-- With the stack of the frame that saves `rbp` and copies the stack arguments. -/
theorem verifyPrepared_satA {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) :
    ∃ s, (preparedVerifyMessageContract p X86_64.abi 400).pre s := by
  have hsz : p.pkLen < 0x10000 ∧ preparedPublicKeyBytes p < 0x7000 := by
    simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  obtain ⟨_, s', _, _, _, hk⟩ := preparePublic_correct C hp _ (runSat_pre hsz.1 (by omega_using [hsz]))
  have hk' : PreparedPublicKey p (verifyPSat p s'.mem).mem 0x1000 :=
    preparedPk_congr (by
      rw [show (verifyPSat p s'.mem).mem =
          patch (patch s'.mem 0x80008 0x80018 stkMem) 0x8000 0x8040 (trBytes p s'.mem) from rfl, patch_bytes (by simp only [BitVec.reduceToNat]; omega_using [hsz]) (by decide),
        patch_bytes (by simp only [BitVec.reduceToNat]; omega_using [hsz]) (by decide)]) hk
  have htr := verifyPSat_tr (m := s'.mem) hsz.2
  refine ⟨verifyPSat p s'.mem, ?_⟩
  have a0 : stackArg (verifyPSat p s'.mem) 0 = 0x10000 := by
    rw [stackArg, show stackArgAddr (verifyPSat p s'.mem) 0 = 0x80008 from rfl]
    refine ((patch_readW' (by decide) (by decide)).trans (patch_readW (by decide) (by decide) (by decide))).trans (by decide)
  have a1 : stackArg (verifyPSat p s'.mem) 1 = 0x8000 := by
    rw [stackArg, show stackArgAddr (verifyPSat p s'.mem) 1 = 0x80010 from rfl]
    refine ((patch_readW' (by decide) (by decide)).trans (patch_readW (by decide) (by decide) (by decide))).trans (by decide)
  have b0 : stackArgAddr (verifyPSat p s'.mem) 0 = 0x80008 := rfl
  simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;>
    sig_pre [preparedVerifyMessageContract, preparedVerifyMessageSig, X86_64.abi, X86_64.argRegs,
      List.range, List.range.loop] <;> sig_and_intros <;> (try simp only [a0, a1, b0])
  all_goals first
    | exact hk'
    | exact htr
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)

theorem verifyPrepared_sat {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) :
    ∃ s, (preparedVerifyMessageContract p X86_64.abi 368).pre s :=
  (verifyPrepared_satA C hp).imp fun _ =>
    Sig.contract_pre_stack (sig := preparedVerifyMessageSig p) (by show 6 ≤ 8; decide) (by decide)

end VG.Proof.MlDsa.X86_64.Message

end

/-!
# ML-DSA on x86-64: external message representatives with prepared keys

The entry wrappers set the kernel's public prepared-key flag to one. The
proofs frame the entire prepared key across the call's return-address write,
so the kernels use its cached polynomials. Correctness, permitted leakage,
ABI preservation and satisfiability establish the public external-`μ`
contracts for every arithmetic implementation.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Sign.Prepared

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Sign
open VG.Proof.MlKem.X86_64 (Keep WP.keep Rel2 relStart relInv)
open VG.Proof.MlDsa.Sign
open VG.Proof.MlDsa.X86_64.Sign
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

def signKP (p : Params) (D : Nat) : Contract isa where
  pre s :=
    s.rd = [⟨s.gpr .rdi, preparedSecretKeyBytes p⟩, ⟨s.gpr .rsi, 64⟩, ⟨s.gpr .rdx, 32⟩] ∧
    s.wr = [⟨s.gpr .rcx, p.sigLen⟩, ⟨s.gpr .r8, scrLen p⟩] ∧
    Region.Disjoint ⟨s.gpr .rdi, preparedSecretKeyBytes p⟩ ⟨s.gpr .rcx, p.sigLen⟩ ∧
    Region.Disjoint ⟨s.gpr .rdi, preparedSecretKeyBytes p⟩ ⟨s.gpr .r8, scrLen p⟩ ∧
    Region.Disjoint ⟨s.gpr .rsi, 64⟩ ⟨s.gpr .rcx, p.sigLen⟩ ∧ Region.Disjoint ⟨s.gpr .rsi, 64⟩ ⟨s.gpr .r8, scrLen p⟩ ∧
    Region.Disjoint ⟨s.gpr .rdx, 32⟩ ⟨s.gpr .rcx, p.sigLen⟩ ∧ Region.Disjoint ⟨s.gpr .rdx, 32⟩ ⟨s.gpr .r8, scrLen p⟩ ∧
    Region.Disjoint ⟨s.gpr .rcx, p.sigLen⟩ ⟨s.gpr .r8, scrLen p⟩ ∧
    (retR s).Disjoint ⟨s.gpr .rdi, preparedSecretKeyBytes p⟩ ∧ (retR s).Disjoint ⟨s.gpr .rsi, 64⟩ ∧
    (retR s).Disjoint ⟨s.gpr .rdx, 32⟩ ∧ (retR s).Disjoint ⟨s.gpr .rcx, p.sigLen⟩ ∧
    (retR s).Disjoint ⟨s.gpr .r8, scrLen p⟩ ∧
    (below (s.gpr .rsp) D).Disjoint ⟨s.gpr .rdi, preparedSecretKeyBytes p⟩ ∧ (below (s.gpr .rsp) D).Disjoint ⟨s.gpr .rsi, 64⟩ ∧
    (below (s.gpr .rsp) D).Disjoint ⟨s.gpr .rdx, 32⟩ ∧ (below (s.gpr .rsp) D).Disjoint ⟨s.gpr .rcx, p.sigLen⟩ ∧
    (below (s.gpr .rsp) D).Disjoint ⟨s.gpr .r8, scrLen p⟩ ∧
    (s.gpr .rdi).toNat + preparedSecretKeyBytes p ≤ 2 ^ 64 ∧ (s.gpr .rsi).toNat + 64 ≤ 2 ^ 64 ∧ (s.gpr .rdx).toNat + 32 ≤ 2 ^ 64 ∧
    (s.gpr .rcx).toNat + p.sigLen ≤ 2 ^ 64 ∧ (s.gpr .r8).toNat + scrLen p ≤ 2 ^ 64 ∧
    D ≤ (s.gpr .rsp).toNat ∧ PreparedSecretKey p s.mem (s.gpr .rdi)
  post s s' :=
    Outcome (fun b => signMu p b (bytesAt s.mem (s.gpr .rdi) p.skLen) (bytesAt s.mem (s.gpr .rsi) 64)
      (bytesAt s.mem (s.gpr .rdx) 32)) ((s'.gpr .rax).setWidth 32) (bytesAt s'.mem (s.gpr .rcx) p.sigLen)
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧
    s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧ s₁.gpr .rsp = s₂.gpr .rsp ∧
    signLeak p (bytesAt s₁.mem (s₁.gpr .rdi) p.skLen) (bytesAt s₁.mem (s₁.gpr .rsi) 64)
        (bytesAt s₁.mem (s₁.gpr .rdx) 32) =
      signLeak p (bytesAt s₂.mem (s₂.gpr .rdi) p.skLen) (bytesAt s₂.mem (s₂.gpr .rsi) 64)
        (bytesAt s₂.mem (s₂.gpr .rdx) 32)

/-- `signKP`, with the addresses of the functions `N` public too (`Abi.withFns`). -/
def signKPN (p : Params) (D : Nat) (N : List String) : Contract isa :=
  { signKP p D with pub := fun s₁ s₂ => (signKP p D).pub s₁ s₂ ∧ ∀ f ∈ N, s₁.syms f = s₂.syms f }

section
variable {p : Params} {S : Nat} {σ s : State} (hp : (signKP p (S + 8)).pre σ) (hs : Moved .r9 1 σ s)
include hp hs

omit hp in
theorem ce_gpr {r : Reg} (h1 : r ≠ .rsp) (h2 : r ≠ .r9) : s.callEntry.gpr r = σ.gpr r := by
  rw [State.callEntry_gpr _ h1, hs.gpr r h2]

omit hp in
theorem ce_rsp : s.callEntry.gpr .rsp = σ.gpr .rsp - 8 := by
  rw [State.callEntry_rsp, hs.gpr .rsp (by decide)]

omit hp in
/-- The return address of the call is below `rsp`, apart from the buffers. -/
theorem ce_bytes (hS : S < 2 ^ 32) {a : Addr} {len : Nat} (hd : (below (σ.gpr .rsp) (S + 8)).Disjoint ⟨a, len⟩)
    (hl : len ≤ 2 ^ 64) : bytesAt s.callEntry.mem a len = bytesAt σ.mem a len := by
  have hf : Frame [below (σ.gpr .rsp) 8] σ.mem s.callEntry.mem := by
    rw [State.callEntry_mem, hs.mem, hs.gpr .rsp (by decide)]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  refine VG.Proof.MlKem.bytesAt_frame hf (fun r hr => ?_) hl
  rw [List.mem_singleton] at hr; subst hr
  exact (hd.sub_left (below_sub (by omega_using []) (by omega_using [hS]))).symm

theorem kpreP (hS : S < 2 ^ 32) : (signK p S).pre s.callEntry := by
  have hp' := hp
  obtain ⟨hrd, hwr, d1, d2, d3, d4, d5, d6, d7, r1, r2, r3, r4, r5, k1, k2, k3, k4, k5, n1, n2, n3, n4, n5, hsp, hprep⟩ := hp'
  have h9 : s.callEntry.gpr .r9 = 1 := by rw [State.callEntry_gpr _ (by decide), hs.r9]
  have hL : skL p s.callEntry = preparedSecretKeyBytes p := by simp only [skL, h9, show (1 : BitVec 64) ≠ 0 by decide, ite_false]
  have e1 := ce_gpr hs (r := .rdi) (by decide) (by decide)
  have e2 := ce_gpr hs (r := .rsi) (by decide) (by decide)
  have e3 := ce_gpr hs (r := .rdx) (by decide) (by decide)
  have e4 := ce_gpr hs (r := .rcx) (by decide) (by decide)
  have e5 := ce_gpr hs (r := .r8) (by decide) (by decide)
  have er := ce_rsp hs
  have hret : Region.Sub (retR s.callEntry) (below (σ.gpr .rsp) (S + 8)) := by
    rw [retR, er]; exact below_sub (sp := σ.gpr .rsp) (a := 8) (by omega_using []) (by omega_using [hS])
  have hbel : Region.Sub (below (s.callEntry.gpr .rsp) S) (below (σ.gpr .rsp) (S + 8)) := by
    rw [er]; exact below_callee _ S
  have hsp' : S ≤ (s.callEntry.gpr .rsp).toNat := by
    rw [er, BitVec.toNat_sub]; have := (σ.gpr .rsp).isLt
    simp only [show (8 : BitVec 64).toNat = 8 from rfl]; omega_using [hsp]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsp', ?_⟩
  all_goals simp only [hL, e1, e2, e3, e4, e5, State.callEntry_rd, State.callEntry_wr, hs.rd, hs.wr]
  · exact hrd
  · exact hwr
  · exact d1
  · exact d2
  · exact d3
  · exact d4
  · exact d5
  · exact d6
  · exact d7
  · exact k1.sub_left hret
  · exact k2.sub_left hret
  · exact k3.sub_left hret
  · exact k4.sub_left hret
  · exact k5.sub_left hret
  · exact k1.sub_left hbel
  · exact k2.sub_left hbel
  · exact k3.sub_left hbel
  · exact k4.sub_left hbel
  · exact k5.sub_left hbel
  · exact n1
  · exact n2
  · exact n3
  · exact n4
  · exact n5
  · intro _
    exact Sign.prepared_congr (ce_bytes hs hS k1 (by omega_using [n1])) hprep

theorem kpostP (hS : S < 2 ^ 32) {s' s₂ : State} (hm : s₂.mem = s'.mem) (hax : s₂.gpr .rax = s'.gpr .rax)
    (h : (signK p S).post s.callEntry s₂) : (signKP p (S + 8)).post σ s' := by
  have hp' := hp
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, k1, k2, k3, _, _, n1, n2, n3, _, _, _⟩ := hp'
  show Outcome _ _ _
  have h' : Outcome _ _ _ := h
  rw [ce_gpr hs (r := .rdi) (by decide) (by decide), ce_gpr hs (r := .rsi) (by decide) (by decide),
    ce_gpr hs (r := .rdx) (by decide) (by decide), ce_gpr hs (r := .rcx) (by decide) (by decide),
    ce_bytes hs hS (k1.sub_right (Region.sub_prefix (by simp only [preparedSecretKeyBytes]; omega_using [])))
      (by simp only [preparedSecretKeyBytes] at n1; omega_using [n1]), ce_bytes hs hS k2 (by omega_using []),
    ce_bytes hs hS k3 (by omega_using []), hm, hax] at h'
  exact h'

end

theorem entryP_correct {p : Params} {S : Nat} {N : List String} {n : String} {c : Prog isa} (hK : KernelFn p S N c)
    (σ : State) (hpre : (signKPN p (S + 8) N).pre σ) :
    ∃ t s', Exec isa (entry n c 1) σ t s' ∧ abiPreserved σ s' ∧ (signKPN p (S + 8) N).post σ s' := by
  have hp' := hpre
  obtain ⟨_, hwr, _, _, _, _, _, _, _, _, _, _, r4, r5, _, _, _, _, _, _, _, _, _, _, hsp, _⟩ := hp'
  have hdep := hK.depth
  have hS := hK.hS
  have main : WP isa (entry n c 1) σ fun s' => abiPreserved σ s' ∧ (signKP p (S + 8)).post σ s' := by
    unfold entry
    refine WP.seq (WP.mono (flag_ok .r9 1 σ) fun s hs => ?_)
    have hs' : Moved .r9 1 σ s := hs
    refine WP.callF hK.ok hK.sp (by omega_using [hdep, hS]) (rd := s.rd) (wr := s.wr)
      (by rw [show s.callEntry.withRegions s.rd s.wr = s.callEntry from rfl]; exact kpreP hpre hs' hS)
      (fun _ _ h => h) (fun _ _ h => h) fun s' _ _ hcs hf hpost hmx => ⟨⟨fun r hr => ?_, ?_, ?_⟩, ?_⟩
    · rw [hcs r hr, hs'.gpr r (by
        simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
    · rw [hs'.wr, hs'.gpr .rsp (by decide), hs'.mem] at hf
      refine hf.readW (r := ⟨σ.gpr .rsp, 8⟩) (Region.contains_self _ _) (fun r hr => ?_) (by decide)
      rcases List.mem_append.mp hr with hr | hr
      · rw [hwr] at hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        exacts [r4, r5]
      · rw [List.mem_singleton] at hr; subst hr
        exact Offset.base_disjoint_below _ (by omega_using [hdep, hS])
    · rw [hmx, hs'.mx]
    · obtain ⟨s₂, hm₂, hg₂, hq⟩ := hpost
      exact kpostP hpre hs' hS hm₂ (hg₂ _ (by decide)) hq
  obtain ⟨t, s', he, ha, hq⟩ := main
  exact ⟨t, s', he, ha, hq⟩

theorem entryP_ct {p : Params} {S : Nat} {N : List String} {n : String} {c : Prog isa} (hK : KernelFn p S N c) :
    ConstantTime isa (signKPN p (S + 8) N).pre (signKPN p (S + 8) N).pub (entry n c 1) := by
  have hS := hK.hS
  refine relStart (Q := fun _ _ => True) ?_
  unfold entry
  refine RelCT.seq (relInv (I' := fun σ s => Moved .r9 1 σ s) (fun σ s _ (hs : s = σ) => by rw [hs]; exact flag_ok .r9 1 σ)
    (block_tr (rs := []) rfl fun _ _ _ r hr => absurd hr (List.not_mem_nil))) ?_
  refine RelCT.callEx (k := signKN p S N) hK.ok hK.ct fun x y ⟨σ₁, σ₂, p₁, p₂, ⟨hpub, hN⟩, h₁, h₂⟩ => ?_
  refine ⟨x.rd, x.wr, y.rd, y.wr, kpreP p₁ h₁ hS, kpreP p₂ h₂ hS, ⟨?_, fun f hf => ?_⟩, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, by rw [h₁.gpr .rsp (by decide), h₂.gpr .rsp (by decide), hpub.2.2.2.2.2.1]⟩
  rotate_left
  · show x.syms f = y.syms f
    rw [h₁.sy, h₂.sy]; exact hN f hf
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := hpub
  have q₁ := p₁; have q₂ := p₂
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, k1, k2, k3, _, _, n1, n2, n3, _, _, _⟩ := q₁
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, l1, l2, l3, _, _, m1, m2, m3, _, _, _⟩ := q₂
  show _ = _ ∧ _
  simp only [State.withRegions_gpr, State.withRegions_mem]
  rw [ce_gpr h₁ (r := .rdi) (by decide) (by decide), ce_gpr h₁ (r := .rsi) (by decide) (by decide),
    ce_gpr h₁ (r := .rdx) (by decide) (by decide), ce_gpr h₁ (r := .rcx) (by decide) (by decide),
    ce_gpr h₁ (r := .r8) (by decide) (by decide), ce_rsp h₁,
    ce_gpr h₂ (r := .rdi) (by decide) (by decide), ce_gpr h₂ (r := .rsi) (by decide) (by decide),
    ce_gpr h₂ (r := .rdx) (by decide) (by decide), ce_gpr h₂ (r := .rcx) (by decide) (by decide),
    ce_gpr h₂ (r := .r8) (by decide) (by decide), ce_rsp h₂,
    ce_bytes h₁ hS (k1.sub_right (Region.sub_prefix (by simp only [preparedSecretKeyBytes]; omega_using [])))
      (by simp only [preparedSecretKeyBytes] at n1; omega_using [n1]), ce_bytes h₁ hS k2 (by omega_using []),
    ce_bytes h₁ hS k3 (by omega_using []),
    ce_bytes h₂ hS (l1.sub_right (Region.sub_prefix (by simp only [preparedSecretKeyBytes]; omega_using [])))
      (by simp only [preparedSecretKeyBytes] at m1; omega_using [m1]), ce_bytes h₂ hS l2 (by omega_using []),
    ce_bytes h₂ hS l3 (by omega_using []),
    State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide), h₁.r9, h₂.r9]
  exact ⟨e1, e2, e3, e4, e5, by rw [e6], e7, rfl⟩

theorem implies {p : Params} (hsat : ∃ s, (preparedSignContract p X86_64.abi 200).pre s) :
    (signKP p 200).Implies (preparedSignContract p X86_64.abi 200) where
  pre := by sig_implies_pre [preparedSignContract, preparedSignSig, signKP, X86_64.abi, X86_64.argRegs]
  post := by sig_implies_post [preparedSignContract, preparedSignSig, signKP, X86_64.abi, X86_64.argRegs]
  pub := by
    intro s₁ s₂ _ _ h
    sig_pub [preparedSignContract, preparedSignSig, signKP, X86_64.abi, X86_64.argRegs] at h
    obtain ⟨hsp, hb, hdi, hsi, hdx, hcx, h8⟩ := h
    exact ⟨hdi, hsi, hdx, hcx, h8, hsp, hb⟩
  sat := hsat

def externalSat (p : Params) (m : Mem) : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0xA000 | .rdx => 0xA100 | .rcx => 0xB000 | .r8 => 0x10000 | .rsp => 0x80000
    | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := m
  rd := [⟨0x1000, preparedSecretKeyBytes p⟩, ⟨0xA000, 64⟩, ⟨0xA100, 32⟩]
  wr := [⟨0xB000, p.sigLen⟩, ⟨0x10000, 8 * scratchWords p⟩]

theorem sat {P : Impl.MlDsa.X86_64.Verify.Prims} (C : Verify.PrimsOk P) {p : Params}
    (hp : p ∈ Verify.params) : ∃ s, (preparedSignContract p X86_64.abi 200).pre s := by
  have hsz : p.skLen < 0x10000 ∧ preparedSecretKeyBytes p < 0x7000 := by
    simp only [Verify.params, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  obtain ⟨_, s', _, _, _, hk⟩ := Verify.Prepare.prepareSecret_correct C hp _
    (Message.runSat_pre hsz.1 (by omega_using [hsz]))
  refine ⟨externalSat p s'.mem, ?_⟩
  simp only [Verify.params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;>
    sig_pre [preparedSignContract, preparedSignSig, X86_64.abi, X86_64.argRegs] <;> sig_and_intros
  all_goals first | exact hk | rfl | decide | exact Region.disjoint_of_sep (by decide)

end VG.Proof.MlDsa.X86_64.Sign.Prepared

namespace VG.Proof.MlDsa.X86_64.Verify.Prepared

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Verify
open VG.Proof.MlKem.X86_64 (Keep WP.keep Rel2 relStart relInv)
open VG.Proof.MlDsa.X86_64.Sign (Moved flag_ok)
open VG.Proof.MlDsa.X86_64.Verify
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

structure VPreP (p : Params) (σ : State) : Prop where
  sp : 40 ≤ (σ.gpr .rsp).toNat
  rd : σ.rd = [⟨σ.gpr .rdi, preparedPublicKeyBytes p⟩, ⟨σ.gpr .rsi, 64⟩, ⟨σ.gpr .rdx, p.sigLen⟩]
  wr : σ.wr = [⟨σ.gpr .rcx, scrLen p⟩]
  d1 : Region.Disjoint ⟨σ.gpr .rdi, preparedPublicKeyBytes p⟩ ⟨σ.gpr .rcx, scrLen p⟩
  d2 : Region.Disjoint ⟨σ.gpr .rsi, 64⟩ ⟨σ.gpr .rcx, scrLen p⟩
  d3 : Region.Disjoint ⟨σ.gpr .rdx, p.sigLen⟩ ⟨σ.gpr .rcx, scrLen p⟩
  r1 : Region.Disjoint ⟨σ.gpr .rsp, 8⟩ ⟨σ.gpr .rdi, preparedPublicKeyBytes p⟩
  r2 : Region.Disjoint ⟨σ.gpr .rsp, 8⟩ ⟨σ.gpr .rsi, 64⟩
  r3 : Region.Disjoint ⟨σ.gpr .rsp, 8⟩ ⟨σ.gpr .rdx, p.sigLen⟩
  r4 : Region.Disjoint ⟨σ.gpr .rsp, 8⟩ ⟨σ.gpr .rcx, scrLen p⟩
  k1 : (below (σ.gpr .rsp) 40).Disjoint ⟨σ.gpr .rdi, preparedPublicKeyBytes p⟩
  k2 : (below (σ.gpr .rsp) 40).Disjoint ⟨σ.gpr .rsi, 64⟩
  k3 : (below (σ.gpr .rsp) 40).Disjoint ⟨σ.gpr .rdx, p.sigLen⟩
  k4 : (below (σ.gpr .rsp) 40).Disjoint ⟨σ.gpr .rcx, scrLen p⟩
  n1 : (σ.gpr .rdi).toNat + preparedPublicKeyBytes p ≤ 2 ^ 64
  n2 : (σ.gpr .rsi).toNat + 64 ≤ 2 ^ 64
  n3 : (σ.gpr .rdx).toNat + p.sigLen ≤ 2 ^ 64
  n4 : (σ.gpr .rcx).toNat + scrLen p ≤ 2 ^ 64
  prep : PreparedPublicKey p σ.mem (σ.gpr .rdi)

/-- The contract of the entry of an encoded key. -/
def verifyKP (p : Params) : Contract isa where
  pre := VPreP p
  post := (verifyK p).post
  pub σ₁ σ₂ := σ₁.gpr .rdi = σ₂.gpr .rdi ∧ σ₁.gpr .rsi = σ₂.gpr .rsi ∧ σ₁.gpr .rdx = σ₂.gpr .rdx ∧
    σ₁.gpr .rcx = σ₂.gpr .rcx ∧ σ₁.gpr .rsp = σ₂.gpr .rsp ∧ vPk p σ₁ = vPk p σ₂ ∧ vMu σ₁ = vMu σ₂ ∧
    vSig p σ₁ = vSig p σ₂

section
variable {p : Params} {σ s : State} (hp : VPreP p σ) (hs : Moved .r8 1 σ s)
include hp hs

omit hp in
theorem ce_gpr {r : Reg} (h1 : r ≠ .rsp) (h2 : r ≠ .r8) : s.callEntry.gpr r = σ.gpr r := by
  rw [State.callEntry_gpr _ h1, hs.gpr r h2]

omit hp in
theorem ce_rsp : s.callEntry.gpr .rsp = σ.gpr .rsp - 8 := by
  rw [State.callEntry_rsp, hs.gpr .rsp (by decide)]

omit hp in
theorem ce_bytes {a : Addr} {len : Nat} (hd : (below (σ.gpr .rsp) 40).Disjoint ⟨a, len⟩) (hl : len ≤ 2 ^ 64) :
    bytesAt s.callEntry.mem a len = bytesAt σ.mem a len := by
  have hf : Frame [below (σ.gpr .rsp) 8] σ.mem s.callEntry.mem := by
    rw [State.callEntry_mem, hs.mem, hs.gpr .rsp (by decide)]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  refine Proof.MlKem.bytesAt_frame hf (fun r hr => ?_) hl
  rw [List.mem_singleton] at hr; subst hr
  exact (hd.sub_left (below_sub (by omega_using []) (by omega_using []))).symm

theorem kpreP : VPre p s.callEntry := by
  have h8 : s.callEntry.gpr .r8 = 1 := by rw [State.callEntry_gpr _ (by decide), hs.r9]
  have hL : pkL p s.callEntry = preparedPublicKeyBytes p := by simp only [pkL, h8, show (1 : BitVec 64) ≠ 0 by decide, ite_false]
  have e1 := ce_gpr hs (r := .rdi) (by decide) (by decide)
  have e2 := ce_gpr hs (r := .rsi) (by decide) (by decide)
  have e3 := ce_gpr hs (r := .rdx) (by decide) (by decide)
  have e4 := ce_gpr hs (r := .rcx) (by decide) (by decide)
  have er := ce_rsp hs
  have hret : Region.Sub ⟨s.callEntry.gpr .rsp, 8⟩ (below (σ.gpr .rsp) 40) := by
    rw [er]; exact below_sub (sp := σ.gpr .rsp) (a := 8) (by omega_using []) (by omega_using [])
  have hbel : Region.Sub (below (s.callEntry.gpr .rsp) 32) (below (σ.gpr .rsp) 40) := by
    rw [er]; exact below_callee _ 32
  have hsp' : 32 ≤ (s.callEntry.gpr .rsp).toNat := by
    rw [er, BitVec.toNat_sub]; have := (σ.gpr .rsp).isLt; have := hp.sp
    simp only [show (8 : BitVec 64).toNat = 8 from rfl]; omega_using [this]
  refine ⟨hsp', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [hL, e1, e2, e3, e4, State.callEntry_rd, State.callEntry_wr, hs.rd, hs.wr]
  · exact hp.rd
  · exact hp.wr
  · exact hp.d1
  · exact hp.d2
  · exact hp.d3
  · exact hp.k1.sub_left hret
  · exact hp.k2.sub_left hret
  · exact hp.k3.sub_left hret
  · exact hp.k4.sub_left hret
  · exact hp.k1.sub_left hbel
  · exact hp.k2.sub_left hbel
  · exact hp.k3.sub_left hbel
  · exact hp.k4.sub_left hbel
  · exact hp.n1
  · exact hp.n2
  · exact hp.n3
  · exact hp.n4
  · intro _
    exact Message.preparedPk_congr (ce_bytes hs hp.k1 (by have := hp.n1; omega_using [this])) hp.prep

theorem kpostP {s' s₂ : State} (hax : s₂.gpr .rax = s'.gpr .rax)
    (h : (verifyK p).post s.callEntry s₂) : (verifyKP p).post σ s' := by
  have hpk : vPk p s.callEntry = vPk p σ := by
    rw [vPk, ce_gpr hs (r := .rdi) (by decide) (by decide), ce_bytes hs (hp.k1.sub_right (Region.sub_prefix (by simp only [preparedPublicKeyBytes]; omega_using []))) (by have := hp.n1; simp only [preparedPublicKeyBytes] at this; omega_using [this])]
  have hmu : vMu s.callEntry = vMu σ := by
    rw [vMu, ce_gpr hs (r := .rsi) (by decide) (by decide), ce_bytes hs hp.k2 (by omega_using [])]
  have hsig : vSig p s.callEntry = vSig p σ := by
    rw [vSig, ce_gpr hs (r := .rdx) (by decide) (by decide), ce_bytes hs hp.k3 (by have := hp.n3; omega_using [this])]
  have hres : res s₂ = res s' := by simp only [res, hax]
  show _ ∨ _
  have h' : _ ∨ _ := h
  rw [hpk, hmu, hsig, hres] at h'
  exact h'

end

theorem entryP_correct {p : Params} {n : String} {c : Prog isa} (hK : KernelFn p c) (σ : State)
    (hpre : VPreP p σ) :
    ∃ t s', Exec isa (entry n c 1) σ t s' ∧ abiPreserved σ s' ∧ (verifyKP p).post σ s' := by
  have hdep := hK.depth
  have hsp := hpre.sp
  have main : WP isa (entry n c 1) σ fun s' => abiPreserved σ s' ∧ (verifyKP p).post σ s' := by
    unfold entry
    refine WP.seq (WP.mono (flag_ok .r8 1 σ) fun s hs => ?_)
    have hs' : Moved .r8 1 σ s := hs
    refine WP.call_mx hK.ok hK.nosp (by omega_using [hdep]) (rd := s.rd) (wr := s.wr)
      (by rw [show s.callEntry.withRegions s.rd s.wr = s.callEntry from rfl]; exact kpreP hpre hs')
      (fun _ _ h => h) (fun _ _ h => h) fun s' _ _ hcs hf _ hpost hmx => ⟨⟨fun r hr => ?_, ?_, ?_⟩, ?_⟩
    · rw [hcs r hr, hs'.gpr r (by
        simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
    · rw [hs'.wr, hs'.gpr .rsp (by decide), hs'.mem] at hf
      refine hf.readW (r := ⟨σ.gpr .rsp, 8⟩) (Region.contains_self _ _) (fun r hr => ?_) (by decide)
      rcases List.mem_append.mp hr with hr | hr
      · rw [hpre.wr] at hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        subst hr; exact hpre.r4
      · rw [List.mem_singleton] at hr; subst hr
        exact Offset.base_disjoint_below _ (by omega_using [hdep])
    · rw [hmx, hs'.mx]
    · obtain ⟨s₂, -, hg₂, hq⟩ := hpost
      exact kpostP hpre hs' (hg₂ _ (by decide)) hq
  obtain ⟨t, s', he, ha, hq⟩ := main
  exact ⟨t, s', he, ha, hq⟩

theorem entryP_ct {p : Params} {n : String} {c : Prog isa} (hK : KernelFn p c) :
    ConstantTime isa (verifyKP p).pre (verifyKP p).pub (entry n c 1) := by
  refine relStart (Q := fun _ _ => True) ?_
  unfold entry
  refine RelCT.seq (relInv (I' := fun σ s => Moved .r8 1 σ s)
    (fun σ s _ (hs : s = σ) => by rw [hs]; exact flag_ok .r8 1 σ)
    (Sign.block_tr (rs := []) rfl fun _ _ _ r hr => absurd hr (List.not_mem_nil))) ?_
  refine RelCT.callEx hK.ok hK.ct fun x y ⟨σ₁, σ₂, p₁, p₂, hpub, h₁, h₂⟩ => ?_
  refine ⟨x.rd, x.wr, y.rd, y.wr, kpreP p₁ h₁, kpreP p₂ h₂, ?_, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, by rw [h₁.gpr .rsp (by decide), h₂.gpr .rsp (by decide), hpub.2.2.2.2.1]⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := hpub
  have hpk : ∀ {σ s}, VPreP p σ → Moved .r8 1 σ s → vPk p s.callEntry = vPk p σ := fun hp hs => by
    rw [vPk, ce_gpr hs (r := .rdi) (by decide) (by decide), ce_bytes hs (hp.k1.sub_right (Region.sub_prefix (by simp only [preparedPublicKeyBytes]; omega_using []))) (by have := hp.n1; simp only [preparedPublicKeyBytes] at this; omega_using [this])]
  have hmu : ∀ {σ s}, VPreP p σ → Moved .r8 1 σ s → vMu s.callEntry = vMu σ := fun hp hs => by
    rw [vMu, ce_gpr hs (r := .rsi) (by decide) (by decide), ce_bytes hs hp.k2 (by omega_using [])]
  have hsig : ∀ {σ s}, VPreP p σ → Moved .r8 1 σ s → vSig p s.callEntry = vSig p σ := fun hp hs => by
    rw [vSig, ce_gpr hs (r := .rdx) (by decide) (by decide), ce_bytes hs hp.k3 (by have := hp.n3; omega_using [this])]
  show _ ∧ _
  simp only [State.withRegions_gpr]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ce_gpr h₁ (r := .rdi) (by decide) (by decide), ce_gpr h₂ (r := .rdi) (by decide) (by decide), e1]
  · rw [ce_gpr h₁ (r := .rsi) (by decide) (by decide), ce_gpr h₂ (r := .rsi) (by decide) (by decide), e2]
  · rw [ce_gpr h₁ (r := .rdx) (by decide) (by decide), ce_gpr h₂ (r := .rdx) (by decide) (by decide), e3]
  · rw [ce_gpr h₁ (r := .rcx) (by decide) (by decide), ce_gpr h₂ (r := .rcx) (by decide) (by decide), e4]
  · rw [ce_rsp h₁, ce_rsp h₂, e5]
  · exact (hpk p₁ h₁).trans (e6.trans (hpk p₂ h₂).symm)
  · exact (hmu p₁ h₁).trans (e7.trans (hmu p₂ h₂).symm)
  · exact (hsig p₁ h₁).trans (e8.trans (hsig p₂ h₂).symm)
  · rw [State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide), h₁.r9, h₂.r9]

theorem implies {p : Params} (hsat : ∃ s, (preparedVerifyContract p X86_64.abi 40).pre s) :
    (verifyKP p).Implies (preparedVerifyContract p X86_64.abi 40) where
  pre s h := by
    sig_pre [preparedVerifyContract, preparedVerifySig, X86_64.abi, VG.X86_64.argRegs] at h
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19⟩ := h
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19⟩
  post s s' _ h := by
    sig_post [preparedVerifyContract, preparedVerifySig, X86_64.abi, VG.X86_64.argRegs]
    exact h
  pub s₁ s₂ _ _ h := by
    sig_pub [preparedVerifyContract, preparedVerifySig, X86_64.abi, VG.X86_64.argRegs] at h
    obtain ⟨hsp, hb, hdi, hsi, hdx, hcx⟩ := h
    have e := map_toNat_inj hb
    obtain ⟨e₁, e₃⟩ := List.append_inj' e (by simp only [Proof.MlKem.bytesAt_length])
    obtain ⟨e₁, e₂⟩ := List.append_inj' e₁ (by simp only [Proof.MlKem.bytesAt_length])
    exact ⟨hdi, hsi, hdx, hcx, hsp, e₁, e₂, e₃⟩
  sat := hsat

def externalSat (p : Params) (m : Mem) : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0xA000 | .rdx => 0xB000 | .rcx => 0x10000 | .rsp => 0x80000
    | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := m
  rd := [⟨0x1000, preparedPublicKeyBytes p⟩, ⟨0xA000, 64⟩, ⟨0xB000, p.sigLen⟩]
  wr := [⟨0x10000, 8 * scratchWords p⟩]

theorem sat {P : Impl.MlDsa.X86_64.Verify.Prims} (C : Verify.PrimsOk P) {p : Params}
    (hp : p ∈ Verify.params) : ∃ s, (preparedVerifyContract p X86_64.abi 232).pre s := by
  have hsz : p.pkLen < 0x10000 ∧ preparedPublicKeyBytes p < 0x7000 := by
    simp only [Verify.params, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  obtain ⟨_, s', _, _, _, hk⟩ := Verify.Prepare.preparePublic_correct C hp _
    (Message.runSat_pre hsz.1 (by omega_using [hsz]))
  refine ⟨externalSat p s'.mem, ?_⟩
  simp only [Verify.params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;>
    sig_pre [preparedVerifyContract, preparedVerifySig, X86_64.abi, X86_64.argRegs] <;> sig_and_intros
  all_goals first | exact hk | rfl | decide | exact Region.disjoint_of_sep (by decide)

end VG.Proof.MlDsa.X86_64.Verify.Prepared

namespace VG.Proof.MlDsa.X86_64.Message

open VG VG.X86_64 VG.Spec.MlDsa
open VG.Proof.MlDsa.X86_64

/-- `vg_mldsa*_sign_prepared` of a variant that calls the body shared by
every variant, `b`. -/
theorem signPreparedEntryV_verified (v : ArithImpl) (Q : Proof.Sha3.X86_64.Permutation) {p : Params} (hp : p ∈ params) (n b : String) :
    Verified X86_64.target (Impl.MlDsa.X86_64.Sign.entry n
      (Impl.MlDsa.X86_64.Sign.signVia (viaNames v Q p) b
        (Impl.MlDsa.X86_64.Sign.sign (Sign.primsWith v.code true Q.callee) p)) 1)
      (preparedSignContract p (X86_64.abi.withFns (viaNames v Q p)) 200) :=
  have hK := kernelVia v Q hp b
  have I := Sign.Prepared.implies (Sign.Prepared.sat (Verify.prims_okWith v) hp)
  VG.X86_64.Scrub.verified_withFns
    (fun s h => let ⟨t, s', he, ha, hq⟩ := Sign.Prepared.entryP_correct (n := n) hK s (I.pre s h)
      ⟨t, s', he, ha, I.post s s' h hq⟩)
    (fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hpub e₁ e₂ => Sign.Prepared.entryP_ct (n := n) hK s₁ s₂ t₁ t₂ s₁' s₂'
      (I.pre _ h₁) (I.pre _ h₂) ⟨I.pub _ _ h₁ h₂ hpub.1, hpub.2⟩ e₁ e₂)
    I.sat

theorem verifyPreparedEntry_verifiedOf {P : Impl.MlDsa.X86_64.Verify.Prims} (C : Verify.PrimsOk P) {p : Params}
    (hp : p ∈ params) (n : String) :
    Verified X86_64.target (Impl.MlDsa.X86_64.Verify.entry n (Impl.MlDsa.X86_64.Verify.verify P p) 1)
      (preparedVerifyContract p X86_64.abi 40) :=
  have hV := verifyFnOf C hp
  have hK : Verify.KernelFn p (Impl.MlDsa.X86_64.Verify.verify P p) :=
    ⟨hV.ok, hV.ct, hV.nosp, hV.depth⟩
  Verified.of_correct (Verify.Prepared.entryP_correct hK) (Verify.Prepared.entryP_ct hK)
    (Verify.Prepared.implies ((Verify.Prepared.sat C hp).imp fun _ =>
      Sig.contract_pre_stackR (sig := preparedVerifySig p) (by show 4 ≤ 6; decide) rfl (by decide)))

theorem verifyPreparedEntry_verified (v : ArithImpl) (Q : Proof.Sha3.X86_64.Permutation) {p : Params}
    (hp : p ∈ params) (n : String) :
    Verified X86_64.target (Impl.MlDsa.X86_64.Verify.entry n
      (Impl.MlDsa.X86_64.Verify.verify (Verify.primsWith v.code Q.callee) p) 1)
      (preparedVerifyContract p X86_64.abi 40) :=
  verifyPreparedEntry_verifiedOf (Verify.prims_okWith v Q) hp n

end VG.Proof.MlDsa.X86_64.Message
