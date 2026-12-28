module

public import VerifiedGarbage.Proof.Pbkdf2.Whole.X86.Lit
public import VerifiedGarbage.Proof.Pbkdf2.Contract
public import VerifiedGarbage.Proof.Pbkdf2.Whole.X86.CT
import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Pbkdf2.Whole.X86.Lit
meta import VerifiedGarbage.Proof.Pbkdf2.Whole.X86.CT
meta import VerifiedGarbage.Proof.Pbkdf2.Md.X86.Md5
meta import VerifiedGarbage.Proof.Pbkdf2.Md.X86.Sha384
meta import VerifiedGarbage.Proof.Pbkdf2.Md.X86.Sha512
meta import VerifiedGarbage.Proof.Pbkdf2.Md.X86.Sha512_224
meta import VerifiedGarbage.Proof.Pbkdf2.Md.X86.Sha512_256
meta import VerifiedGarbage.Proof.Framework.KernelRfl
public import VerifiedGarbage.Proof.Pbkdf2.Md.X86.Md5
public import VerifiedGarbage.Proof.Pbkdf2.Md.X86.Sha384
public import VerifiedGarbage.Proof.Pbkdf2.Md.X86.Sha512
public import VerifiedGarbage.Proof.Pbkdf2.Md.X86.Sha512_224
public import VerifiedGarbage.Proof.Pbkdf2.Md.X86.Sha512_256

/-!
# PBKDF2-HMAC on x86 (32-bit), the whole derivation: the instances

The generic proof (`CT.lean`) at each hash function of
`Proof/Pbkdf2/Md/X86/Hashes.lean`: the functions it calls are verified by
their own registration files, the taint checks are evaluated by the kernel,
and a state satisfies the shared contract (`pbkSat`).
-/

@[expose] public section

namespace VG.Proof.Pbkdf2.Whole.X86

open VG.X86
open VG.Impl.Pbkdf2.Whole.X86 (Fns)
open VG.Proof.Pbkdf2.Stream.X86 (nosp_of md5OK sha384OK sha512OK sha512_224OK sha512_256OK)

/-! ## MD5 -/

theorem md5_checks : Checks md5F := by
  refine {
    pro := ⟨?_, ?_⟩
    cmp := ⟨?_, ?_⟩
    hk1 := ⟨?_, ?_⟩
    hk3 := ⟨?_, ?_⟩
    hk5 := ⟨?_, ?_⟩
    hk7 := ⟨?_, ?_⟩
    short := ⟨?_, ?_⟩
    su1 := ⟨?_, ?_⟩
    su3 := ⟨?_, ?_⟩
    su4 := ⟨?_, ?_⟩
    init := ⟨?_, ?_⟩
    b1 := ⟨?_, ?_⟩
    b2 := ⟨?_, ?_⟩
    b4 := ⟨?_, ?_⟩
    b6 := ⟨?_, ?_⟩
    b7 := ⟨?_, ?_⟩
    ld := ⟨?_, ?_⟩
    tail := ⟨?_, ?_⟩
    restore := ⟨?_, ?_⟩ }
  taint_decide_all

def md5OKF : FnsOK md5F := by
  refine {
    hH := md5OK
    Wi := 48
    Wf := 48
    Wt := 48
    hi := .of_verified Proof.Pbkdf2.Md.X86.Instances.md5_init
    hf := .of_verified Proof.Pbkdf2.Md.X86.Instances.md5_finalize
    it := .of_verified Proof.Pbkdf2.Md.X86.Instances.md5_iterate
    hiSp := nosp_of ?_
    hfSp := nosp_of ?_
    itSp := nosp_of ?_
    hiSU := ?_
    hfSU := ?_
    itSU := ?_
    hiFp := ?_
    hfFp := ?_
    itFp := ?_
    hWi := by decide
    hWf := by decide
    hWt := by decide
    hWH := by decide
    hW := by decide
    hDB := by decide
    hBS := by decide
    fits := by decide }
  taint_decide_all

theorem md5_sat : ∃ s, (Proof.Pbkdf2.Instance.pbkdf2ScratchContract Spec.Hmac.md5I X86.abi 76).pre s := by
  sig_implies_sat [Proof.Pbkdf2.Instance.pbkdf2ScratchContract, Proof.Pbkdf2.pbkdf2ScratchContract, Proof.Pbkdf2.pbkdf2ScratchSig, Spec.Pbkdf2.pbkdf2Pre, Spec.Pbkdf2.pbkdf2Post,
    Spec.Hmac.Instance.pbkdf2Scratch, Spec.Hmac.md5I, Spec.Hmac.md5S, Spec.Hmac.md5, X86.abi,
    X86.argSlots, X86.argVal, X86.argBytes] [pbkSat, pbkMem] using pbkSat 128

theorem md5 : Verified X86.target md5F.pbkdf2 (Proof.Pbkdf2.Instance.pbkdf2ScratchContract Spec.Hmac.md5I X86.abi 76) :=
  verified md5OKF md5_checks rfl rfl md5_sat

/-! ## SHA-384 -/

theorem sha384_checks : Checks sha384F := by
  refine {
    pro := ⟨?_, ?_⟩
    cmp := ⟨?_, ?_⟩
    hk1 := ⟨?_, ?_⟩
    hk3 := ⟨?_, ?_⟩
    hk5 := ⟨?_, ?_⟩
    hk7 := ⟨?_, ?_⟩
    short := ⟨?_, ?_⟩
    su1 := ⟨?_, ?_⟩
    su3 := ⟨?_, ?_⟩
    su4 := ⟨?_, ?_⟩
    init := ⟨?_, ?_⟩
    b1 := ⟨?_, ?_⟩
    b2 := ⟨?_, ?_⟩
    b4 := ⟨?_, ?_⟩
    b6 := ⟨?_, ?_⟩
    b7 := ⟨?_, ?_⟩
    ld := ⟨?_, ?_⟩
    tail := ⟨?_, ?_⟩
    restore := ⟨?_, ?_⟩ }
  taint_decide_all

def sha384OKF : FnsOK sha384F := by
  refine {
    hH := sha384OK
    Wi := 234
    Wf := 234
    Wt := 234
    hi := .of_verified Proof.Pbkdf2.Md.X86.Instances.sha384_init
    hf := .of_verified Proof.Pbkdf2.Md.X86.Instances.sha384_finalize
    it := .of_verified Proof.Pbkdf2.Md.X86.Instances.sha384_iterate
    hiSp := nosp_of ?_
    hfSp := nosp_of ?_
    itSp := nosp_of ?_
    hiSU := ?_
    hfSU := ?_
    itSU := ?_
    hiFp := ?_
    hfFp := ?_
    itFp := ?_
    hWi := by decide
    hWf := by decide
    hWt := by decide
    hWH := by decide
    hW := by decide
    hDB := by decide
    hBS := by decide
    fits := by decide }
  taint_decide_all

theorem sha384_sat : ∃ s, (Proof.Pbkdf2.Instance.pbkdf2ScratchContract Spec.Hmac.sha384I X86.abi 76).pre s := by
  sig_implies_sat [Proof.Pbkdf2.Instance.pbkdf2ScratchContract, Proof.Pbkdf2.pbkdf2ScratchContract, Proof.Pbkdf2.pbkdf2ScratchSig, Spec.Pbkdf2.pbkdf2Pre, Spec.Pbkdf2.pbkdf2Post,
    Spec.Hmac.Instance.pbkdf2Scratch, Spec.Hmac.sha384I, Spec.Hmac.sha384S, Spec.Hmac.sha384, X86.abi,
    X86.argSlots, X86.argVal, X86.argBytes] [pbkSat, pbkMem] using pbkSat 426

theorem sha384 : Verified X86.target sha384F.pbkdf2 (Proof.Pbkdf2.Instance.pbkdf2ScratchContract Spec.Hmac.sha384I X86.abi 76) :=
  verified sha384OKF sha384_checks rfl rfl sha384_sat

/-! ## SHA-512 -/

theorem sha512_checks : Checks sha512F := by
  refine {
    pro := ⟨?_, ?_⟩
    cmp := ⟨?_, ?_⟩
    hk1 := ⟨?_, ?_⟩
    hk3 := ⟨?_, ?_⟩
    hk5 := ⟨?_, ?_⟩
    hk7 := ⟨?_, ?_⟩
    short := ⟨?_, ?_⟩
    su1 := ⟨?_, ?_⟩
    su3 := ⟨?_, ?_⟩
    su4 := ⟨?_, ?_⟩
    init := ⟨?_, ?_⟩
    b1 := ⟨?_, ?_⟩
    b2 := ⟨?_, ?_⟩
    b4 := ⟨?_, ?_⟩
    b6 := ⟨?_, ?_⟩
    b7 := ⟨?_, ?_⟩
    ld := ⟨?_, ?_⟩
    tail := ⟨?_, ?_⟩
    restore := ⟨?_, ?_⟩ }
  taint_decide_all

def sha512OKF : FnsOK sha512F := by
  refine {
    hH := sha512OK
    Wi := 234
    Wf := 234
    Wt := 234
    hi := .of_verified Proof.Pbkdf2.Md.X86.Instances.sha512_init
    hf := .of_verified Proof.Pbkdf2.Md.X86.Instances.sha512_finalize
    it := .of_verified Proof.Pbkdf2.Md.X86.Instances.sha512_iterate
    hiSp := nosp_of ?_
    hfSp := nosp_of ?_
    itSp := nosp_of ?_
    hiSU := ?_
    hfSU := ?_
    itSU := ?_
    hiFp := ?_
    hfFp := ?_
    itFp := ?_
    hWi := by decide
    hWf := by decide
    hWt := by decide
    hWH := by decide
    hW := by decide
    hDB := by decide
    hBS := by decide
    fits := by decide }
  taint_decide_all

theorem sha512_sat : ∃ s, (Proof.Pbkdf2.Instance.pbkdf2ScratchContract Spec.Hmac.sha512I X86.abi 76).pre s := by
  sig_implies_sat [Proof.Pbkdf2.Instance.pbkdf2ScratchContract, Proof.Pbkdf2.pbkdf2ScratchContract, Proof.Pbkdf2.pbkdf2ScratchSig, Spec.Pbkdf2.pbkdf2Pre, Spec.Pbkdf2.pbkdf2Post,
    Spec.Hmac.Instance.pbkdf2Scratch, Spec.Hmac.sha512I, Spec.Hmac.sha512S, Spec.Hmac.sha512, X86.abi,
    X86.argSlots, X86.argVal, X86.argBytes] [pbkSat, pbkMem] using pbkSat 426

theorem sha512 : Verified X86.target sha512F.pbkdf2 (Proof.Pbkdf2.Instance.pbkdf2ScratchContract Spec.Hmac.sha512I X86.abi 76) :=
  verified sha512OKF sha512_checks rfl rfl sha512_sat

/-! ## SHA-512/224 -/

theorem sha512_224_checks : Checks sha512_224F := by
  refine {
    pro := ⟨?_, ?_⟩
    cmp := ⟨?_, ?_⟩
    hk1 := ⟨?_, ?_⟩
    hk3 := ⟨?_, ?_⟩
    hk5 := ⟨?_, ?_⟩
    hk7 := ⟨?_, ?_⟩
    short := ⟨?_, ?_⟩
    su1 := ⟨?_, ?_⟩
    su3 := ⟨?_, ?_⟩
    su4 := ⟨?_, ?_⟩
    init := ⟨?_, ?_⟩
    b1 := ⟨?_, ?_⟩
    b2 := ⟨?_, ?_⟩
    b4 := ⟨?_, ?_⟩
    b6 := ⟨?_, ?_⟩
    b7 := ⟨?_, ?_⟩
    ld := ⟨?_, ?_⟩
    tail := ⟨?_, ?_⟩
    restore := ⟨?_, ?_⟩ }
  taint_decide_all

def sha512_224OKF : FnsOK sha512_224F := by
  refine {
    hH := sha512_224OK
    Wi := 234
    Wf := 234
    Wt := 234
    hi := .of_verified Proof.Pbkdf2.Md.X86.Instances.sha512_224_init
    hf := .of_verified Proof.Pbkdf2.Md.X86.Instances.sha512_224_finalize
    it := .of_verified Proof.Pbkdf2.Md.X86.Instances.sha512_224_iterate
    hiSp := nosp_of ?_
    hfSp := nosp_of ?_
    itSp := nosp_of ?_
    hiSU := ?_
    hfSU := ?_
    itSU := ?_
    hiFp := ?_
    hfFp := ?_
    itFp := ?_
    hWi := by decide
    hWf := by decide
    hWt := by decide
    hWH := by decide
    hW := by decide
    hDB := by decide
    hBS := by decide
    fits := by decide }
  taint_decide_all

theorem sha512_224_sat : ∃ s, (Proof.Pbkdf2.Instance.pbkdf2ScratchContract Spec.Hmac.sha512_224I X86.abi 76).pre s := by
  sig_implies_sat [Proof.Pbkdf2.Instance.pbkdf2ScratchContract, Proof.Pbkdf2.pbkdf2ScratchContract, Proof.Pbkdf2.pbkdf2ScratchSig, Spec.Pbkdf2.pbkdf2Pre, Spec.Pbkdf2.pbkdf2Post,
    Spec.Hmac.Instance.pbkdf2Scratch, Spec.Hmac.sha512_224I, Spec.Hmac.sha512_224S, Spec.Hmac.sha512_224, X86.abi,
    X86.argSlots, X86.argVal, X86.argBytes] [pbkSat, pbkMem] using pbkSat 426

theorem sha512_224 : Verified X86.target sha512_224F.pbkdf2 (Proof.Pbkdf2.Instance.pbkdf2ScratchContract Spec.Hmac.sha512_224I X86.abi 76) :=
  verified sha512_224OKF sha512_224_checks rfl rfl sha512_224_sat

/-! ## SHA-512/256 -/

theorem sha512_256_checks : Checks sha512_256F := by
  refine {
    pro := ⟨?_, ?_⟩
    cmp := ⟨?_, ?_⟩
    hk1 := ⟨?_, ?_⟩
    hk3 := ⟨?_, ?_⟩
    hk5 := ⟨?_, ?_⟩
    hk7 := ⟨?_, ?_⟩
    short := ⟨?_, ?_⟩
    su1 := ⟨?_, ?_⟩
    su3 := ⟨?_, ?_⟩
    su4 := ⟨?_, ?_⟩
    init := ⟨?_, ?_⟩
    b1 := ⟨?_, ?_⟩
    b2 := ⟨?_, ?_⟩
    b4 := ⟨?_, ?_⟩
    b6 := ⟨?_, ?_⟩
    b7 := ⟨?_, ?_⟩
    ld := ⟨?_, ?_⟩
    tail := ⟨?_, ?_⟩
    restore := ⟨?_, ?_⟩ }
  taint_decide_all

def sha512_256OKF : FnsOK sha512_256F := by
  refine {
    hH := sha512_256OK
    Wi := 234
    Wf := 234
    Wt := 234
    hi := .of_verified Proof.Pbkdf2.Md.X86.Instances.sha512_256_init
    hf := .of_verified Proof.Pbkdf2.Md.X86.Instances.sha512_256_finalize
    it := .of_verified Proof.Pbkdf2.Md.X86.Instances.sha512_256_iterate
    hiSp := nosp_of ?_
    hfSp := nosp_of ?_
    itSp := nosp_of ?_
    hiSU := ?_
    hfSU := ?_
    itSU := ?_
    hiFp := ?_
    hfFp := ?_
    itFp := ?_
    hWi := by decide
    hWf := by decide
    hWt := by decide
    hWH := by decide
    hW := by decide
    hDB := by decide
    hBS := by decide
    fits := by decide }
  taint_decide_all

theorem sha512_256_sat : ∃ s, (Proof.Pbkdf2.Instance.pbkdf2ScratchContract Spec.Hmac.sha512_256I X86.abi 76).pre s := by
  sig_implies_sat [Proof.Pbkdf2.Instance.pbkdf2ScratchContract, Proof.Pbkdf2.pbkdf2ScratchContract, Proof.Pbkdf2.pbkdf2ScratchSig, Spec.Pbkdf2.pbkdf2Pre, Spec.Pbkdf2.pbkdf2Post,
    Spec.Hmac.Instance.pbkdf2Scratch, Spec.Hmac.sha512_256I, Spec.Hmac.sha512_256S, Spec.Hmac.sha512_256, X86.abi,
    X86.argSlots, X86.argVal, X86.argBytes] [pbkSat, pbkMem] using pbkSat 426

theorem sha512_256 : Verified X86.target sha512_256F.pbkdf2 (Proof.Pbkdf2.Instance.pbkdf2ScratchContract Spec.Hmac.sha512_256I X86.abi 76) :=
  verified sha512_256OKF sha512_256_checks rfl rfl sha512_256_sat

end VG.Proof.Pbkdf2.Whole.X86
