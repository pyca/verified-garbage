module

public import VerifiedGarbage.Proof.Camellia.X86.CtrFinal
public import VerifiedGarbage.Proof.Camellia.X86.SseScrub
public import VerifiedGarbage.Impl.Camellia.X86.SseFn
import VerifiedGarbage.Proof.Camellia.X86.SseLit
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Camellia.X86.CtrFinal
meta import VerifiedGarbage.Proof.Camellia.X86.SseScrub
meta import VerifiedGarbage.Impl.Camellia.X86.SseFn
meta import VerifiedGarbage.Proof.Camellia.X86.SseLit
meta import VerifiedGarbage.Proof.Framework.X86.Lit
meta import VerifiedGarbage.Proof.Framework.Lit

/-!
# `CamelliaCtr` on x86 (32-bit): XMM registers, without AES-NI

`Impl.Camellia.X86.Sse.Fn.ctr`, CTR over the core that enciphers sixteen
blocks at a time, as emitted: `vg_camellia_ctr` itself, with the stack that
`vg_camellia_ctr_final` leaves the code it calls
(`Proof.Camellia.X86.CtrFinal.calleeK`), and the doublewords that function
zeroes when it calls it.
-/

@[expose] public section

namespace VG.Proof.Variants.CamelliaCtr.X86.Sse2

open VG VG.X86 VG.X86.Scrub

def variant : Proof.Camellia.X86.CtrFinal.CtrImpl where
  name := "vg_camellia_ctr"
  code := Impl.Camellia.X86.Sse.Fn.ctr
  ok := Proof.Camellia.X86.Sse.Scrub.ctr_fnK.1
  ct := Proof.Camellia.X86.Sse.Scrub.ctr_fnK.2.1
  nosp := NoSp.of_all (by unfold Impl.Camellia.X86.Sse.Fn.ctr; lit_decide)
  stack := by unfold Impl.Camellia.X86.Sse.Fn.ctr; lit_decide
  direct := by unfold Impl.Camellia.X86.Sse.Fn.ctr; lit_decide
  spSafe := Code.all_of_spTest (by unfold Impl.Camellia.X86.Sse.Fn.ctr; lit_decide)
  fp := by unfold Impl.Camellia.X86.Sse.Fn.ctr; lit_decide
  suffix := ""
  features := []
  words := Impl.Camellia.X86.Sse.Fn.ctrFinalWords
  wordsOk := by decide
  residue := by exact ⟨_, by taint_decide_ct⟩

end VG.Proof.Variants.CamelliaCtr.X86.Sse2
