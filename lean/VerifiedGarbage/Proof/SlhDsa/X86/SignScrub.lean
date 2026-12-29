module

-- separate module: the kernel's evaluation of the cleanup's side conditions, which a registration file may not hold

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Proof.Framework.X86.FramedScrub
meta import VerifiedGarbage.Proof.Framework.X86.FramedScrub
meta import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Proof.SlhDsa.X86.SignInst
public import VerifiedGarbage.Impl.SlhDsa.X86.Fn
public import VerifiedGarbage.Proof.Framework.X86.ScrubProved
public import VerifiedGarbage.Proof.Framework.X86.ScrubCall
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.SlhDsa.X86.SignInst
meta import VerifiedGarbage.Impl.SlhDsa.X86.Fn
meta import VerifiedGarbage.Proof.Framework.X86.ScrubProved
meta import VerifiedGarbage.Proof.Framework.X86.ScrubCall
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86.Lit
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.AddrArith

/-!
# SLH-DSA (SHAKE) on x86 (32-bit): signing without secret residue

Signing as emitted (`Impl.SlhDsa.X86.Fn.sign`: the 128 bytes below its stack
pointer wiped, then the caller-saved registers but `eax` cleared), over any
implementation `T` of `thash4` (`Inst.fnsOf`), meets its contract in constant
time and returns without secret residue (`sign128s_scrubbed`, …): its code is
its code over the stub `stubFns`, whose `thash4` is empty, with `T`'s where it
calls it (`Fill`), so the kernel evaluates what the cleanup needs of the stub
(`scrubFSide`, within 100 bytes) once for each parameter set. Its
postcondition reads the memory on return only within `sig` (`signOut`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.Sign

open VG VG.X86 VG.X86.Scrub
open VG.Spec.SlhDsa

/-- The `n` bytes at `q` read the memory only within a region at `q` of at
least `n` bytes. -/
theorem bytesAt_of' {m₁ m₂ : Mem} {q : Addr} {N n : Nat} (hn : n ≤ N)
    (h : ∀ a, Region.Contains ⟨q, N⟩ a 1 → m₁ a = m₂ a) :
    Spec.Sha3.bytesAt m₂ q n = Spec.Sha3.bytesAt m₁ q n := by
  simp only [Spec.Sha3.bytesAt]
  refine List.map_congr_left fun i hi => (h _ ?_).symm
  have hi := List.mem_range.mp hi
  simp only [Region.Contains, Offset.add_sub_cancel_left, BitVec.toNat_ofNat]
  have := Nat.mod_le i (2 ^ 64)
  omega_using [this, hi, hn]

theorem signOut (p : Params) (stack : Nat) :
    PostOut (signContract p X86.abi stack) ((signSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      simp only [signSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have e := bytesAt_of' (Nat.le_refl _) hb.2.2.2.2.1
      revert h
      show (match formatMessage (Spec.Sha3.bytesAt m ctx (cl.setWidth 32).toNat)
          (Spec.Sha3.bytesAt m msg (ml.setWidth 32).toNat) with
        | none => r = 2 ∧ Spec.Sha3.bytesAt m₁ sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen
        | some M' => r = 1 ∧ Spec.Sha3.bytesAt m₁ sig p.sigLen =
            signInternal p M' (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m rnd p.n)) →
        (match formatMessage (Spec.Sha3.bytesAt m ctx (cl.setWidth 32).toNat)
          (Spec.Sha3.bytesAt m msg (ml.setWidth 32).toNat) with
        | none => r = 2 ∧ Spec.Sha3.bytesAt m₂ sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen
        | some M' => r = 1 ∧ Spec.Sha3.bytesAt m₂ sig p.sigLen =
            signInternal p M' (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m rnd p.n))
      rw [e]
      exact id

/-- The contract reads the memory only within the buffers. -/
theorem sign_local (p : Params) {M : ISA} (A : Abi M) : LocalContract A (signSig p) fun n => signContract p A n := by
  entry_local [signSig]

/-- The code as emitted never writes `esp` itself. -/
theorem signFn_spSafe {p : Params} (hp : p = shake_128s ∨ p = shake_128f ∨ p = shake_256s)
    (T : Thash4Impl p.family p.n) (set : String) :
    (Impl.SlhDsa.X86.Fn.sign p (Inst.fnsOf p T set)).all (fun i => !isa.writesSp i) = true :=
  X86.Scrub.framedWiped_spSafe <| scrubAll_spSafe (writesSp_of_noSp (sign_nosp (checks hp).2.2 (Inst.fors_nosp hp T set)
    (Inst.xmss_nosp hp T set)))

/-! ## Over any `thash4` -/

/-- The functions signing calls, with an empty `thash4`. -/
def stubFnsS : Impl.SlhDsa.X86.Shake.Fns := ⟨"t", .block [], "w", "l", "x", "f", "t", .block []⟩

def stubS128s : Prog isa := Impl.SlhDsa.X86.Shake.sign shake_128s stubFnsS
def stubS128f : Prog isa := Impl.SlhDsa.X86.Shake.sign shake_128f stubFnsS
def stubS256s : Prog isa := Impl.SlhDsa.X86.Shake.sign shake_256s stubFnsS

theorem sideS128s : scrubFSide stubS128s [] 100 = true := by lit_decide
theorem sideS128f : scrubFSide stubS128f [] 100 = true := by lit_decide
theorem sideS256s : scrubFSide stubS256s [] 100 = true := by lit_decide

/-- What the cleanup needs of signing's code over `T`, from the stub's. -/
theorem sign_side {p : Params} (hp : p = shake_128s ∨ p = shake_128f ∨ p = shake_256s)
    (T : Thash4Impl p.family p.n) (set : String) :
    scrubFSide (Impl.SlhDsa.X86.Shake.sign p (Inst.fnsOf p T set)) [] 128 = true := by
  have hT : calleeSide T.code 28 = true := by
    have h := T.sideMax
    rcases hp with rfl | rfl | rfl <;> exact h
  rcases hp with rfl | rfl | rfl
  · exact scrubFSide_of_fill (n := 28) (m := 100) (a := stubS128s) (by unfold stubS128s; fill_calls) sideS128s
  · exact scrubFSide_of_fill (n := 28) (m := 100) (a := stubS128f) (by unfold stubS128f; fill_calls) sideS128f
  · exact scrubFSide_of_fill (n := 28) (m := 100) (a := stubS256s) (by unfold stubS256s; fill_calls) sideS256s

/-- `vg_slhdsa_shake_*_sign` as emitted, over any implementation `T` of
`thash4`, meets its contract in constant time and returns without secret
residue. -/
theorem sign_scrubbed {p : Params} (hp : p = shake_128s ∨ p = shake_128f ∨ p = shake_256s)
    (T : Thash4Impl p.family p.n) (module name set : String) :
    VerifiedScrubbed X86.target (Impl.SlhDsa.X86.Fn.sign p (Inst.fnsOf p T set))
      ((signApi p module name).contract X86.abi (128 + 48)) 32 :=
  framedWipedOf (K := fun n => signContract p X86.abi n) (sign_local p X86.abi)
    (by rcases hp with rfl | rfl | rfl <;> x86_frame_sat)
    (hc := (Frameable.of_scrub (sign_side hp T set) (writesSp_of_noSp
      (sign_nosp (checks hp).2.2 (Inst.fors_nosp hp T set) (Inst.xmss_nosp hp T set)))).scrubAll _)
    (hm := rfl) (hp := rfl) <|
  verifiedScrubbedAll (api := signApi p module name)
    { code := Impl.SlhDsa.X86.Shake.sign p (Inst.fnsOf p T set)
      verified := sign_verified hp T set
      spSafe := writesSp_of_noSp (sign_nosp (checks hp).2.2 (Inst.fors_nosp hp T set) (Inst.xmss_nosp hp T set)) }
    (by exact signOut p _) (sign_side hp T set)

/-! The parameter sets, as their registrations name them. -/

theorem sign128s_scrubbed (T : Thash4Impl .shake 16) :
    VerifiedScrubbed X86.target (Impl.SlhDsa.X86.Fn.sign shake_128s (Inst.fnsOf shake_128s T "128s"))
      (signShake_128sApi.contract X86.abi (128 + 48)) 32 :=
  sign_scrubbed (.inl rfl) T "slhdsa_shake_128s" "SLH-DSA-SHAKE-128s" "128s"

theorem sign128s_spSafe (T : Thash4Impl .shake 16) :
    (Impl.SlhDsa.X86.Fn.sign shake_128s (Inst.fnsOf shake_128s T "128s")).all (fun i => !isa.writesSp i) = true :=
  signFn_spSafe (.inl rfl) T "128s"

theorem sign128f_scrubbed (T : Thash4Impl .shake 16) :
    VerifiedScrubbed X86.target (Impl.SlhDsa.X86.Fn.sign shake_128f (Inst.fnsOf shake_128f T "128f"))
      (signShake_128fApi.contract X86.abi (128 + 48)) 32 :=
  sign_scrubbed (.inr (.inl rfl)) T "slhdsa_shake_128f" "SLH-DSA-SHAKE-128f" "128f"

theorem sign128f_spSafe (T : Thash4Impl .shake 16) :
    (Impl.SlhDsa.X86.Fn.sign shake_128f (Inst.fnsOf shake_128f T "128f")).all (fun i => !isa.writesSp i) = true :=
  signFn_spSafe (.inr (.inl rfl)) T "128f"

theorem sign256s_scrubbed (T : Thash4Impl .shake 32) :
    VerifiedScrubbed X86.target (Impl.SlhDsa.X86.Fn.sign shake_256s (Inst.fnsOf shake_256s T "256s"))
      (signShake_256sApi.contract X86.abi (128 + 48)) 32 :=
  sign_scrubbed (.inr (.inr rfl)) T "slhdsa_shake_256s" "SLH-DSA-SHAKE-256s" "256s"

theorem sign256s_spSafe (T : Thash4Impl .shake 32) :
    (Impl.SlhDsa.X86.Fn.sign shake_256s (Inst.fnsOf shake_256s T "256s")).all (fun i => !isa.writesSp i) = true :=
  signFn_spSafe (.inr (.inr rfl)) T "256s"

end VG.Proof.SlhDsa.X86.Sign
