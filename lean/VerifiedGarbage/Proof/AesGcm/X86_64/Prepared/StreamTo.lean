module

import VerifiedGarbage.Proof.AesGcm.X86_64.StreamTo.Verified
import VerifiedGarbage.Proof.AesGcm.X86_64.Prepared.Verified
public import VerifiedGarbage.Proof.AesGcm.ScratchPreparedTo
public import VerifiedGarbage.Proof.Gcm.PreparedContract
public import VerifiedGarbage.Proof.Gcm.OutOfPlaceContract
public import VerifiedGarbage.Impl.AesGcm.X86_64.StreamTo
public import VerifiedGarbage.Proof.AesGcm.X86_64.StreamTo.BlkCall
public import VerifiedGarbage.Impl.StackScratch.X86_64
public import VerifiedGarbage.Proof.Gcm.X86_64.Prepared.Context
import VerifiedGarbage.Proof.AesGcm.X86_64.StreamTo.CT
import VerifiedGarbage.Proof.Framework.X86_64.StackArgScratch
public import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.AesGcm.X86_64.Fast.CT
public import VerifiedGarbage.Proof.AesGcm.X86_64.Split.Verified
import VerifiedGarbage.Proof.AesGcm.X86_64.BlocksTo.Piece
import VerifiedGarbage.Proof.AesGcm.X86_64.Short.SealFin
public import VerifiedGarbage.Impl.AesGcm.X86_64.Fast
public import VerifiedGarbage.Proof.AesGcm.X86_64.Split.PrefixNCT
public import VerifiedGarbage.Proof.AesGcm.X86_64.Split.CT
import VerifiedGarbage.Proof.Gcm.X86_64.Cached.OnePass
import VerifiedGarbage.Proof.Gcm.X86_64.StitchZ.Lit
meta import VerifiedGarbage.Proof.Gcm.X86_64.StitchZ.Lit
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Split.PrefixNCT
meta import VerifiedGarbage.Proof.Gcm.X86_64.Cached.OnePass
public import VerifiedGarbage.Proof.Gcm.X86_64.Cached.PhaseOne
meta import VerifiedGarbage.Proof.Gcm.X86_64.Cached.PhaseOne
public import VerifiedGarbage.Proof.Gcm.X86_64.StitchR.SetupFin
meta import VerifiedGarbage.Proof.Gcm.X86_64.StitchR.SetupFin
import VerifiedGarbage.Proof.AesGcm.X86_64.Gather.CopyLoop
import VerifiedGarbage.Proof.AesGcm.X86_64.CTBase
meta import VerifiedGarbage.Proof.AesGcm.X86_64.StreamTo.CT
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Gather.CopyLoop
meta import VerifiedGarbage.Proof.AesGcm.X86_64.CTBase
public import VerifiedGarbage.Proof.AesGcm.X86_64.Short.Tab
import VerifiedGarbage.Proof.Framework.Cold
meta import VerifiedGarbage.Proof.Framework.Cold
import VerifiedGarbage.Proof.Framework.Omega
public import VerifiedGarbage.Proof.AesGcm.X86_64.Callee
import VerifiedGarbage.Proof.AesGcm.X86_64.Split.PrefixOk
import VerifiedGarbage.Proof.AesGcm.X86_64.Gather.Copy
import VerifiedGarbage.Proof.AesGcm.X86_64.Fn
import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
import VerifiedGarbage.Proof.Gcm.X86_64.Pclmul.Exec
import VerifiedGarbage.Proof.AesGcm.X86_64.Short.Finish
import VerifiedGarbage.Proof.AesGcm.X86_64.Fast.TailCT
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Exec
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Short.Tab
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Callee
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Split.PrefixOk
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Gather.Copy
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Fn
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
meta import VerifiedGarbage.Proof.Gcm.X86_64.Pclmul.Exec
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Short.Finish
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Fast.TailCT
meta import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.X86_64.Exec

/-! ### `AesGcm.X86_64.Fast.Verified`, which the modules that import this one used -/

section

/-! ### `AesGcm.X86_64.Split.OnePassZ`, which only this module used -/

section

/-!
# AES-GCM `seal_split` on x86-64: the one-pass loops

Untrusted: everything here is checked by Lean. What `prefixN` needs of its
loop (`EncNOk`, the taint check from `encNRegs`, and that no instruction
loads `MXCSR` or writes `rsp` and nothing is pushed), for the loop on
512-bit registers (`StitchZHTo.encN`, from its literal) and for that on
256-bit ones (`StitchR.encN`).
-/

@[expose] public section

namespace VG.Proof.AesGcm.X86_64.Split

open VG VG.X86_64

theorem encNR_ok {np : Nat} {hpn : 8 ≤ np ∧ np ≤ 24} (hS : Gcm.X86_64.StitchR.SetupFin np hpn) :
    EncNOk np hpn Impl.Gcm.X86_64.StitchR.encN :=
  fun hp hm hn => Gcm.X86_64.StitchR.encN_ok hS hp hm hn

theorem encNZ_ok (h1 : Gcm.X86_64.StitchZHTo.PhaseOne) : EncNOk 24 (by decide) Impl.Gcm.X86_64.StitchZHTo.encN :=
  fun hp hm hn => Gcm.X86_64.StitchZHTo.encN_ok h1 hp hm hn

end VG.Proof.AesGcm.X86_64.Split

end

end

/-!
# AES-GCM `seal_split` on x86-64 with a prepared key context: `Verified`

Untrusted: everything here is checked by Lean. `vg_aes_gcm_seal_split_prepared`
takes the path for TLS records (`Fast.sel`) before `splitMid` if the
implementations have `seal`'s short path (`splitMidR`), which needs the CPU
features of the loops on 512-bit registers; it meets the shared contract of
`Spec/Gcm/Prepared.lean` as `Split.sealSplitP_framed` does
(`sealSplitPrepared_framed`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.Split

variable {np : Nat} {hpn : 8 ≤ np ∧ np ≤ 24}

open VG VG.X86_64 VG.Impl.AesGcm.X86_64
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Proof.AesGcm.X86_64.StreamTo (BlkToFn)
open VG.Proof.AesGcm.X86_64.Short (ShortFacts)
open VG.Proof.AesGcm.X86_64.Fast (fastCond_mx fastCond_spSafe fastCond_xdepth fastAad_mx fastAad_spSafe
  fastAad_xdepth)

/-- The one-pass loop named `n`. -/
def _root_.VG.Proof.AesGcm.X86_64.OnePassName.code : OnePassName → Prog isa
  | .r => Impl.Gcm.X86_64.StitchR.encN
  | .z => Impl.Gcm.X86_64.StitchZHTo.encN

theorem _root_.VG.Proof.AesGcm.X86_64.OnePassName.ok (hF : ShortFacts) :
    ∀ n : OnePassName, (n = .z → np = 24) → EncNOk np hpn n.code
  | .r, _ => encNR_ok (hF.setupFin np hpn)
  | .z, h => by obtain rfl := h rfl; exact encNZ_ok hF.phaseOneZ

/-- The whole blocks of the path for TLS records: in one pass if `v` takes
them so (`SealSplit.prefixN`, with its loop; on 256-bit registers, one to
three whole blocks without it, `SealSplit.prefixS`), and otherwise by `fTo`
(`SealSplit.prefix`). -/
def _root_.VG.Proof.AesGcm.X86_64.GcmImpl.splitPre (v : GcmImpl) (fTo : Fn) : Prog isa :=
  match v.onePass with
  | some .r => SealSplit.prefixS ⟨v.ctr.callee.name, v.ctr.callee.code⟩ fTo OnePassName.r.code
  | some .z => SealSplit.prefixN fTo OnePassName.z.code
  | none => SealSplit.prefix fTo

section
variable (v : GcmImpl) (B : BlkFn CtxMode.prepared) (T : BlkToFn CtxMode.prepared)

end

end VG.Proof.AesGcm.X86_64.Split

end

end

/-! # Prepared-context StreamTo contracts -/

@[expose] public section

set_option linter.unusedSimpArgs false
