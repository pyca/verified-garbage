module

public import VerifiedGarbage.Proof.Pbkdf2.Md.X86_64.Variant
public import VerifiedGarbage.Impl.Pbkdf2.Md.X86_64.Fn
public import VerifiedGarbage.Proof.Framework.X86_64.Scrub
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
public import VerifiedGarbage.Proof.Framework.X86_64.Registration
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Framework.X86_64.StackArgScratch
public import VerifiedGarbage.Proof.Framework.X86_64.GoScratch
import VerifiedGarbage.Proof.Pbkdf2.Scratch

/-!
# PBKDF2 over a variant, wiping its whole frame (x86-64)

`Pbkdf2Impl`: PBKDF2's `pbkdf2` over an `MdHash`, whose code the residue
analysis does not follow (it reloads `out_len` from a frame slot the
analysis loses), followed by the cleanup with every granule of its stack
wiped (`Impl.Scrub.X86_64.scrubAll`), which needs no analysis, only the
cleanup's side conditions of its code, which the variant evaluates. It runs once per derived key, so wiping its whole
frame costs nothing next to its iterations. The function runs inside a
frame record in Go's shape (`Impl.Frame.X86_64.goFramed`), where its stack
argument sits 16 bytes higher (`withStackArgScratchG`).
-/

@[expose] public section

namespace VG.Proof.Pbkdf2.Md.X86_64

open VG.X86_64 VG.X86_64.Scrub VG.Impl.Scrub.X86_64 VG.Impl.StackScratch.X86_64

/-- What PBKDF2's cleanup needs of `v`'s code (`Pbkdf2Impl.side`). -/
noncomputable def MdHash.pbkdf2Side (v : MdHash) (lv : VecLevel) : Bool :=
  scrubSideG (Impl.StackScratch.X86_64.withStackArgScratchG (pbkdf2Frame v.H) 16 1 v.H.pbkdf2)
    (24 + pbkdf2Frame v.H) (Spec.Pbkdf2.pbkdf2Sig.retBits 64) lv true
    (wipeKs (chunksA (24 + pbkdf2Frame v.H))) (chunksA (24 + pbkdf2Frame v.H))
    (gsAll (wipeKs (chunksA (24 + pbkdf2Frame v.H)))) []

/-- PBKDF2's `pbkdf2` over the variant `v`: `pbkdf2` with its working space
in a frame of its own (`withStackArgScratchG`), with what its cleanup, which wipes
every granule of its stack (`Impl.Scrub.X86_64.scrubAll`), needs of its code:
the level of its vector registers and the cleanup's other conditions
(`side`), which the variant evaluates once (by `lit_decide`). -/
structure Pbkdf2Impl where
  v : MdHash
  level : VecLevel
  side : v.pbkdf2Side level = true

/-- `p`'s code as emitted, its code and then its cleanup inside a frame
record (`Impl.Pbkdf2.Md.X86_64.Fn.pbkdf2`), meets its contract in constant
time and returns without secret residue. -/
theorem Pbkdf2Impl.scrubbed (p : Pbkdf2Impl) :
    VerifiedScrubbed target (Impl.Pbkdf2.Md.X86_64.Fn.pbkdf2 p.level p.v.H)
      (p.v.I.pbkdf2Contract abi (24 + pbkdf2Frame p.v.H + 16)) (Spec.Pbkdf2.pbkdf2Sig.retBits 64) := by
  unfold Spec.Hmac.Instance.pbkdf2Contract Spec.Pbkdf2.pbkdf2Contract
  have hsat := p.v.pbkdf2Sat
  unfold Spec.Hmac.Instance.pbkdf2Contract Spec.Pbkdf2.pbkdf2Contract at hsat
  exact goVerifiedScrubbedSideG (lm := Impl.Pbkdf2.Md.X86_64.Fn.pbkdf2Lm p.v.H) p.level
    (sig := Spec.Pbkdf2.pbkdf2Sig) (nm := "scratch") (e := .u64) (n := p.v.H.W + p.v.H.S)
    (pre := Spec.Pbkdf2.pbkdf2Pre p.v.I.S 64) (post := Spec.Pbkdf2.pbkdf2Post p.v.I.S 64)
    (wa := true) (stack := 24) (bytes := pbkdf2Frame p.v.H) p.v.pbkdf2 (by decide)
    (by
      have : X86_64.nStack Spec.Pbkdf2.pbkdf2Sig = 1 := rfl
      have := p.v.pbkdf2Small
      simp only [pbkdf2Frame, Elem.size]; omega_arith)
    p.v.pbkdf2Sp (Callees.pbkdf2XD p.v.K p.v.C)
    (Proof.Pbkdf2.pbkdf2Pre_local p.v.I.S _) (Proof.Pbkdf2.pbkdf2Post_local p.v.I.S _)
    (fun vs m m₁ m₂ r hl _ hb => Proof.Pbkdf2.pbkdf2PostOut_local p.v.I.S _ vs m m₁ m₂ r hl hb)
    hsat p.side (h64 := by have := p.v.pbkdf2Small; simp only [pbkdf2Frame]; omega_arith)

/-- No instruction of `p`'s code as emitted writes `rsp`. -/
theorem Pbkdf2Impl.spSafeFn (p : Pbkdf2Impl) :
    (Impl.Pbkdf2.Md.X86_64.Fn.pbkdf2 p.level p.v.H).all (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe (scrubKs_spSafe (withStackArgScratchG_spSafe p.v.pbkdf2Sp))

end VG.Proof.Pbkdf2.Md.X86_64
