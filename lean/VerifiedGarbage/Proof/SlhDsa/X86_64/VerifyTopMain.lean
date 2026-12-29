module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.VerifyTopTail
public import VerifiedGarbage.Proof.SlhDsa.X86_64.VerifyTopPro
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.RelCTAssoc

/-!
# SLH-DSA (SHAKE) on x86-64, `verify`: the frame's body

Untrusted: everything here is checked by Lean. From the frame's push
(`Pushed`), `verifyBody` returns, in `rax`, 1 if the root the signature gives
is `PK.root` and 0 if not (`vOk`), with the callee-saved registers restored
(`body_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.VerifyTop

open VG VG.X86_64
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86_64 (Layout)

/-- `M′` of a run. -/
abbrev vMp (L : VL) (m₀ : Mem) : List Byte :=
  [0, BitVec.ofNat 8 L.ctxLen.toNat] ++ bytesAt m₀ L.ctx L.ctxLen.toNat ++ bytesAt m₀ L.msg L.len.toNat

/-- The digest of a run: `H_msg(R, PK.seed, PK.root, M′)`. -/
abbrev vDigest (p : Params) (L : VL) (m₀ : Mem) : List Byte :=
  hMsg p (bytesAt m₀ L.sig L.n) (bytesAt m₀ L.pk L.n) (bytesAt m₀ (L.pk + BitVec.ofNat 64 L.n) L.n) (vMp L m₀)

theorem vDigest_shake {p : Params} (hf : p.family = .shake) (L : VL) (m₀ : Mem) :
    vDigest p L m₀ = Spec.Sha3.shake256 (hIn L m₀) p.m := by
  simp only [vDigest, hMsg, hf, hIn, vMp, List.append_assoc]

/-- Whether the signature of a run is valid, as the code computes it. -/
def vOk (p : Params) (L : VL) (m₀ : Mem) : Bool :=
  let sd := splitDigest p (vDigest p L m₀)
  (htFold p (forsPkFromSig p (bytesAt m₀ (L.sig + BitVec.ofNat 64 p.n) p.forsSigLen) sd.1 (bytesAt m₀ L.pk L.n)
      (forsAdrs (Proof.SlhDsa.layerTree 0 sd.2.1) sd.2.2))
    (sigHt p L m₀) (bytesAt m₀ L.pk L.n) sd.2.1 sd.2.2 p.d).1 == bytesAt m₀ (L.pk + BitVec.ofNat 64 L.n) L.n

variable {L : VL} {g : Reg → BitVec 64} {m₀ : Mem}

/-- What follows the digest, in every family: from the digest at
`oDigest`, FORS's public key, the hypertree, the comparison and the epilogue. -/
theorem vrest_ok {p : Params} {f : Impl.SlhDsa.X86_64.Shake.Fns} (T4 : Thash4Impl p.family p.n) (ht : f.t4 = T4.code)
    (hp : VPar p) (hmx : (Impl.SlhDsa.X86_64.Verify.forsPk p f).allInstrs (fun i => !loadsMxcsr i) = true)
    (hsp : NoSp (Impl.SlhDsa.X86_64.Verify.forsPk p f)) (hst : T4.stack + 16 ≤ L.st) (hL : L.Ok) (hn : L.n = p.n)
    (hfam : L.fam = p.family) (hsl : L.sigL = p.sigLen) {gv : Impl.SlhDsa.X86_64.Verify.VFns} (hV : XmssCT.PkFns p L.st gv) {t₂ : State}
    (hc₂ : Ctx L g m₀ t₂) (hd₂ : bytesAt t₂.mem (at' L.S Layout.oDigest) p.m = vDigest p L m₀) :
    WP isa (Impl.SlhDsa.X86_64.Verify.verifyTail p f gv) t₂ (TailPost L g m₀ (if vOk p L m₀ then 1 else 0)) := by
  have hsl2 : p.n + p.forsSigLen ≤ L.sigL := by rw [hsl, hp.sigLen]; omega
  unfold Impl.SlhDsa.X86_64.Verify.verifyTail
  refine WP.assoc (WP.seq (WP.mono (fors_ok T4 ht hp hmx hsp hst hL hn hfam hsl2 gv.forsPkName hc₂)
    fun t₃ ⟨hc₃, v0, v1, hm₃⟩ => ?_))
  refine WP.seq (WP.mono (start_ok hp hL hc₃ v0 v1 hm₃) fun t₄ hI₄ => ?_)
  refine WP.seq (WP.mono (loop_ok hp hL hn hfam hsl hV (dTree_lt hp _ _) (dLeaf_lt hp _ _) hI₄) fun t₅ hI₅ => ?_)
  refine WP.seq (WP.mono (cmp_ok hp hI₅.ctx) fun t₆ ⟨hc₆, hz⟩ => ?_)
  refine WP.mono (result_ok hc₆ _ hz) fun t' h => ?_
  have e : decide (bytesAt t₅.mem (at' L.S Layout.oMsg) p.n = bytesAt t₅.mem (at' L.S Layout.oPkRoot) p.n) =
      vOk p L m₀ := by
    rw [hI₅.msg, show p.n = L.n from hn.symm, hI₅.ctx.kRoot]
    simp only [vOk, dTree, dLeaf, hd₂, hn]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]
  rw [e] at h
  exact h

theorem body_ok {p : Params} (hfs : p.family = .shake) {f : Impl.SlhDsa.X86_64.Shake.Fns} (T4 : Thash4Impl p.family p.n) (ht : f.t4 = T4.code)
    (hp : VPar p) (hmx : (Impl.SlhDsa.X86_64.Verify.forsPk p f).allInstrs (fun i => !loadsMxcsr i) = true)
    (hsp : NoSp (Impl.SlhDsa.X86_64.Verify.forsPk p f)) (hst : T4.stack + 16 ≤ L.st) (hL : L.Ok) (hn : L.n = p.n) (hfam : L.fam = p.family)
    (hsl : L.sigL = p.sigLen) {gv : Impl.SlhDsa.X86_64.Verify.VFns} (hV : XmssCT.PkFns p L.st gv) {u : State} (hu : Pushed L g m₀ u) :
    WP isa (Impl.SlhDsa.X86_64.Verify.verifyBody p f gv) u (TailPost L g m₀ (if vOk p L m₀ then 1 else 0)) := by
  have hsl1 : L.n ≤ L.sigL := by rw [hsl, hp.sigLen, hn]; omega
  unfold Impl.SlhDsa.X86_64.Verify.verifyBody
  refine WP.seq (WP.mono (pro_ok hL hn (hfam.trans hfs) hu) fun t₁ hc₁ => ?_)
  refine WP.seq (WP.mono (hash_ok hL hn hsl1 hp.m64 hc₁) fun t₂ ⟨hc₂, hd₂⟩ => ?_)
  exact vrest_ok T4 ht hp hmx hsp hst hL hn hfam hsl hV hc₂ (by rw [hd₂, vDigest_shake hfs])

end VG.Proof.SlhDsa.X86_64.VerifyTop
