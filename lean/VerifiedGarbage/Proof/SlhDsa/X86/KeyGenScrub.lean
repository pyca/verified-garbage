module

-- separate module: the kernel's evaluation of the cleanup's side conditions, which a registration file may not hold

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Proof.Framework.X86.FramedScrub
meta import VerifiedGarbage.Proof.Framework.X86.FramedScrub
meta import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Proof.SlhDsa.X86.KeyGen
public import VerifiedGarbage.Proof.SlhDsa.X86.Instances
public import VerifiedGarbage.Impl.SlhDsa.X86.Fn
public import VerifiedGarbage.Proof.Framework.X86.ScrubProved
public import VerifiedGarbage.Proof.Framework.X86.ScrubCall
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.SlhDsa.X86.KeyGen
meta import VerifiedGarbage.Proof.SlhDsa.X86.Instances
meta import VerifiedGarbage.Impl.SlhDsa.X86.Fn
meta import VerifiedGarbage.Proof.Framework.X86.ScrubProved
meta import VerifiedGarbage.Proof.Framework.X86.ScrubCall
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86.Lit
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.AddrArith

/-!
# SLH-DSA (SHAKE) on x86 (32-bit): key generation without secret residue

Key generation as emitted (`Impl.SlhDsa.X86.Fn.keyGen`: the 128 bytes below
its stack pointer wiped, then the caller-saved registers cleared, all below a frame record), over any
implementation `T` of `thash4` and the internal functions above it
(`Inst.fnsOf`), meets its contract in constant time and returns without
secret residue (`keyGen128s_scrubbed`, …): its code is its code over the
stub `stubFns`, whose `thash4` is empty, with `T`'s where it calls it
(`Fill`), so the kernel evaluates what the cleanup needs of the stub
(`scrubFSide`: its frames and calls within 100 bytes, no indirect call, no
MMX) once for each parameter set, and `T` states what it needs of its own
code, within 28 bytes (`Thash4Impl.sideMax`). Its postcondition reads the
memory on return only within `sk` and `pk` (`keyGenOut`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.KeyGen

open VG VG.X86 VG.X86.Scrub
open VG.Spec.SlhDsa

/-- The `n` bytes at `q` read the memory only within a region at `q` of at
least `n` bytes. -/
theorem bytesAt_of {m₁ m₂ : Mem} {q : Addr} {N n : Nat} (hn : n ≤ N)
    (h : ∀ a, Region.Contains ⟨q, N⟩ a 1 → m₁ a = m₂ a) :
    Spec.Sha3.bytesAt m₂ q n = Spec.Sha3.bytesAt m₁ q n := by
  simp only [Spec.Sha3.bytesAt]
  refine List.map_congr_left fun i hi => (h _ ?_).symm
  have hi := List.mem_range.mp hi
  simp only [Region.Contains, Offset.add_sub_cancel_left, BitVec.toNat_ofNat]
  have := Nat.mod_le i (2 ^ 64)
  omega_using [this, hi, hn]

theorem keyGenOut (p : Params) (stack : Nat) :
    PostOut (keyGenContract p X86.abi stack) ((keyGenSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [seeds, sk, pk, sc], _ =>
      simp only [keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show (Spec.Sha3.bytesAt m₂ sk p.skLen, Spec.Sha3.bytesAt m₂ pk p.pkLen) = _
      rw [bytesAt_of (Nat.le_refl _) hb.2.1, bytesAt_of (Nat.le_refl _) hb.2.2.1]
      exact h

/-- The contract reads the memory only within the buffers. -/
theorem keyGen_local (p : Params) {M : ISA} (A : Abi M) : LocalContract A (keyGenSig p) fun n => keyGenContract p A n := by
  entry_local [keyGenSig]

/-- `vg_slhdsa_shake_*_keygen` as emitted, from `xmssTree`'s `Verified`. -/
theorem keyGen_scrubbed_of {p : Params} (hps : Sets p) (module name : String) {f : Impl.SlhDsa.X86.Shake.Fns}
    {stkX : Nat} (hst : stkX ≤ 100)
    (hvX : Verified X86.target (Impl.SlhDsa.X86.Shake.xmssCode p f) (xmssContract p stkX))
    (hspX : NoSp (Impl.SlhDsa.X86.Shake.xmssCode p f)) (hsuX : stackUse (Impl.SlhDsa.X86.Shake.xmssCode p f) ≤ stkX)
    (hfpX : noFp (Impl.SlhDsa.X86.Shake.xmssCode p f) = true)
    (hs : scrubFSide (Impl.SlhDsa.X86.Shake.keyGen p f) [] 128 = true) :
    VerifiedScrubbed X86.target (Impl.SlhDsa.X86.Fn.keyGen p f) (keyGenContract p X86.abi (128 + 32)) 0 :=
  framedWipedOf (keyGen_local p X86.abi) (by rcases hps with rfl | rfl | rfl <;> x86_frame_sat)
    (hc := (Frameable.of_scrub hs (writesSp_of_noSp (keyGen_nosp hps hspX))).scrubAll _) (hm := rfl) (hp := rfl) <|
  verifiedScrubbedAll (api := keyGenApi p module name)
    { code := Impl.SlhDsa.X86.Shake.keyGen p f
      verified := keyGen_verified hps hst hvX hspX hsuX hfpX
      spSafe := writesSp_of_noSp (keyGen_nosp hps hspX) }
    (by exact keyGenOut p _) hs

/-- The code as emitted never writes `esp` itself. -/
theorem keyGenFn_spSafe {p : Params} (hps : Sets p) {f : Impl.SlhDsa.X86.Shake.Fns}
    (hspX : NoSp (Impl.SlhDsa.X86.Shake.xmssCode p f)) :
    (Impl.SlhDsa.X86.Fn.keyGen p f).all (fun i => !isa.writesSp i) = true :=
  X86.Scrub.framedWiped_spSafe (scrubAll_spSafe (writesSp_of_noSp (keyGen_nosp hps hspX)))

/-! ## Over any `thash4` -/

/-- The functions key generation calls, with an empty `thash4`, by names of the stub's own. -/
def stubFns : Impl.SlhDsa.X86.Shake.Fns := ⟨"t", .block [], "w", "l", "x", "f", "t", .block []⟩

/-- Key generation over the stub, whose cleanup's side condition the kernel
evaluates (`side128s`, …). -/
def stub128s : Prog isa := Impl.SlhDsa.X86.Shake.keyGen shake_128s stubFns
def stub128f : Prog isa := Impl.SlhDsa.X86.Shake.keyGen shake_128f stubFns
def stub256s : Prog isa := Impl.SlhDsa.X86.Shake.keyGen shake_256s stubFns

theorem side128s : scrubFSide stub128s [] 100 = true := by lit_decide
theorem side128f : scrubFSide stub128f [] 100 = true := by lit_decide
theorem side256s : scrubFSide stub256s [] 100 = true := by lit_decide

/-- What the cleanup needs of `T`'s code, with the 28 bytes the wipe leaves it. -/
theorem side_of {p : Params} (hp : p = shake_128s ∨ p = shake_128f ∨ p = shake_256s)
    (T : Thash4Impl p.family p.n) : calleeSide T.code 28 = true := by
  have h := T.sideMax
  rcases hp with rfl | rfl | rfl <;> exact h

/-- What the cleanup needs of key generation's code over `T`, from the stub's. -/
theorem keyGen_side {p : Params} (hp : p = shake_128s ∨ p = shake_128f ∨ p = shake_256s)
    (T : Thash4Impl p.family p.n) (set : String) :
    scrubFSide (Impl.SlhDsa.X86.Shake.keyGen p (Inst.fnsOf p T set)) [] 128 = true := by
  have hT := side_of hp T
  rcases hp with rfl | rfl | rfl
  · exact scrubFSide_of_fill (n := 28) (m := 100) (a := stub128s) (by unfold stub128s; fill_calls) side128s
  · exact scrubFSide_of_fill (n := 28) (m := 100) (a := stub128f) (by unfold stub128f; fill_calls) side128f
  · exact scrubFSide_of_fill (n := 28) (m := 100) (a := stub256s) (by unfold stub256s; fill_calls) side256s

/-- `vg_slhdsa_shake_*_keygen` as emitted, over any implementation `T` of
`thash4`, meets its contract in constant time and returns without secret
residue. -/
theorem keyGen_scrubbed {p : Params} (hp : p = shake_128s ∨ p = shake_128f ∨ p = shake_256s)
    (T : Thash4Impl p.family p.n) (module name set : String) :
    VerifiedScrubbed X86.target (Impl.SlhDsa.X86.Fn.keyGen p (Inst.fnsOf p T set))
      ((keyGenApi p module name).contract X86.abi (128 + 32)) 0 := by
  have := Inst.stack_le hp T
  exact keyGen_scrubbed_of hp module name (stkX := T.stack + 72) (by omega) (Inst.xmss_verified hp T set)
    (Inst.xmss_nosp hp T set) (Inst.xmss_stackUse T set) (Inst.xmss_fp hp T set) (keyGen_side hp T set)

/-! The parameter sets, as their registrations name them. -/

theorem keyGen128s_scrubbed (T : Thash4Impl .shake 16) :
    VerifiedScrubbed X86.target (Impl.SlhDsa.X86.Fn.keyGen shake_128s (Inst.fnsOf shake_128s T "128s"))
      (keyGenShake_128sApi.contract X86.abi (128 + 32)) 0 :=
  keyGen_scrubbed (.inl rfl) T "slhdsa_shake_128s" "SLH-DSA-SHAKE-128s" "128s"

theorem keyGen128s_spSafe (T : Thash4Impl .shake 16) :
    (Impl.SlhDsa.X86.Fn.keyGen shake_128s (Inst.fnsOf shake_128s T "128s")).all
      (fun i => !isa.writesSp i) = true :=
  keyGenFn_spSafe (.inl rfl) (Inst.xmss_nosp (.inl rfl) T "128s")

theorem keyGen128f_scrubbed (T : Thash4Impl .shake 16) :
    VerifiedScrubbed X86.target (Impl.SlhDsa.X86.Fn.keyGen shake_128f (Inst.fnsOf shake_128f T "128f"))
      (keyGenShake_128fApi.contract X86.abi (128 + 32)) 0 :=
  keyGen_scrubbed (.inr (.inl rfl)) T "slhdsa_shake_128f" "SLH-DSA-SHAKE-128f" "128f"

theorem keyGen128f_spSafe (T : Thash4Impl .shake 16) :
    (Impl.SlhDsa.X86.Fn.keyGen shake_128f (Inst.fnsOf shake_128f T "128f")).all
      (fun i => !isa.writesSp i) = true :=
  keyGenFn_spSafe (.inr (.inl rfl)) (Inst.xmss_nosp (.inr (.inl rfl)) T "128f")

theorem keyGen256s_scrubbed (T : Thash4Impl .shake 32) :
    VerifiedScrubbed X86.target (Impl.SlhDsa.X86.Fn.keyGen shake_256s (Inst.fnsOf shake_256s T "256s"))
      (keyGenShake_256sApi.contract X86.abi (128 + 32)) 0 :=
  keyGen_scrubbed (.inr (.inr rfl)) T "slhdsa_shake_256s" "SLH-DSA-SHAKE-256s" "256s"

theorem keyGen256s_spSafe (T : Thash4Impl .shake 32) :
    (Impl.SlhDsa.X86.Fn.keyGen shake_256s (Inst.fnsOf shake_256s T "256s")).all
      (fun i => !isa.writesSp i) = true :=
  keyGenFn_spSafe (.inr (.inr rfl)) (Inst.xmss_nosp (.inr (.inr rfl)) T "256s")

end VG.Proof.SlhDsa.X86.KeyGen
