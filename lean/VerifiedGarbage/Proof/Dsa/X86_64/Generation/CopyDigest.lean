module
public import VerifiedGarbage.Impl.Ffdh.X86_64.ParameterCandidate.WitnessCut
public import VerifiedGarbage.Proof.Bignum.Words
public import VerifiedGarbage.Proof.MlKem.X86_64.Wp
public import VerifiedGarbage.Spec.Rsa.Contract
public import VerifiedGarbage.Proof.Framework.X86_64.Call

import VerifiedGarbage.Proof.Ffdh.X86_64.ParameterCandidate.WitnessCut
import VerifiedGarbage.Proof.Bignum.X86_64.Loop
import VerifiedGarbage.TCB.X86_64.Isa
import VerifiedGarbage.TCB.X86_64.State

/-! # Copy a complete digest using the shared byte loop -/

@[expose] public section
namespace VG.Proof.Dsa.X86_64.Generation
open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64

theorem copyBytes_ok {s : State} {rp op : Addr} {bs : List Byte}
    (hlen : 2 ≤ bs.length ∧ bs.length ≤ 1024)
    (hrp : s.gpr .rsi = rp) (hop : s.gpr .rdi = op)
    (hn : s.gpr .rcx = BitVec.ofNat 64 bs.length)
    (hbits : s.gpr .rdx = BitVec.ofNat 64 (8 * bs.length))
    (hrd : ∀ i < bs.length, InRegions (s.rd ++ s.wr) (off rp i) 1)
    (hwr : ∀ i < bs.length, InRegions s.wr (off op i) 1)
    (hbytes : ∀ i < bs.length, s.mem (off rp i) = bs.getD i 0)
    (hsep : ∀ i < bs.length, ∀ j < bs.length, off rp i ≠ off op j)
    (hret : ∀ i < bs.length, ¬ (below (s.gpr .rsp) 8).Contains (off rp i) 1 ∧
      ¬ (below (s.gpr .rsp) 8).Contains (off op i) 1) :
    WP isa Impl.Ffdh.X86_64.ParameterCandidate.witnessCut s fun t =>
      Spec.Rsa.bytesAt t.mem op bs.length = bs ∧
      (∀ a, (∀ i < bs.length, a ≠ off op i) → ¬ (below (s.gpr .rsp) 8).Contains a 1 → t.mem a = s.mem a) ∧
      Keep [.rax, .rdx, .r8, .r9, .r10, .r11, .rcx] s t := by
  refine WP.mono (Ffdh.X86_64.ParameterCandidate.witnessCut_ok
    (by omega_using [hlen]) (by omega_using [hlen]) (by omega_using []) hrp hop hn hbits hrd hwr hbytes hsep hret)
    fun t ⟨hb, _, hf, hk⟩ => ?_
  refine ⟨?_, hf, hk⟩
  rw [show (8 * bs.length - 1) % 8 = 7 by omega_using [hlen]] at hb
  rw [hb]
  cases bs with
  | nil => simp at hlen
  | cons b bs =>
    change (b &&& BitVec.allOnes 8) :: bs = b :: bs
    rw [BitVec.and_allOnes]

theorem copyDigest_ok {s : State} {rp op : Addr} {bs : List Byte}
    (hlen : bs.length = 20 ∨ bs.length = 32)
    (hrp : s.gpr .rsi = rp) (hop : s.gpr .rdi = op)
    (hn : s.gpr .rcx = BitVec.ofNat 64 bs.length)
    (hbits : s.gpr .rdx = BitVec.ofNat 64 (8 * bs.length))
    (hrd : ∀ i < bs.length, InRegions (s.rd ++ s.wr) (off rp i) 1)
    (hwr : ∀ i < bs.length, InRegions s.wr (off op i) 1)
    (hbytes : ∀ i < bs.length, s.mem (off rp i) = bs.getD i 0)
    (hsep : ∀ i < bs.length, ∀ j < bs.length, off rp i ≠ off op j)
    (hret : ∀ i < bs.length, ¬ (below (s.gpr .rsp) 8).Contains (off rp i) 1 ∧
      ¬ (below (s.gpr .rsp) 8).Contains (off op i) 1) :
    WP isa Impl.Ffdh.X86_64.ParameterCandidate.witnessCut s fun t =>
      Spec.Rsa.bytesAt t.mem op bs.length = bs ∧
      (∀ a, (∀ i < bs.length, a ≠ off op i) → ¬ (below (s.gpr .rsp) 8).Contains a 1 → t.mem a = s.mem a) ∧
      Keep [.rax, .rdx, .r8, .r9, .r10, .r11, .rcx] s t := by
  exact copyBytes_ok (by omega_using [hlen]) hrp hop hn hbits hrd hwr hbytes hsep hret

end VG.Proof.Dsa.X86_64.Generation
