module

-- separate module: the kernel's evaluation of the cleanup's side conditions, which a registration file may not hold

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Proof.Framework.X86.FramedScrub
meta import VerifiedGarbage.Proof.Framework.X86.FramedScrub
meta import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Proof.SlhDsa.X86.VerifyTopMain
public import VerifiedGarbage.Proof.SlhDsa.X86.KeyGenScrub
public import VerifiedGarbage.Proof.SlhDsa.X86.Instances
public import VerifiedGarbage.Impl.SlhDsa.X86.Fn
public import VerifiedGarbage.Proof.Framework.X86.ScrubProved
public import VerifiedGarbage.Proof.Framework.X86.ScrubCall
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86.Lit
meta import VerifiedGarbage.Proof.SlhDsa.X86.VerifyTopMain
meta import VerifiedGarbage.Proof.SlhDsa.X86.KeyGenScrub
meta import VerifiedGarbage.Proof.SlhDsa.X86.Instances
meta import VerifiedGarbage.Impl.SlhDsa.X86.Fn
meta import VerifiedGarbage.Proof.Framework.X86.ScrubProved
meta import VerifiedGarbage.Proof.Framework.X86.ScrubCall
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86.Lit

/-!
# SLH-DSA (SHAKE) on x86 (32-bit): verification without secret residue

Verification as emitted (`Impl.SlhDsa.X86.Fn.verify`: the 92 bytes below its
stack pointer wiped, then the caller-saved registers cleared but `eax`, the
result), over any implementation `T` of `thash4` and the internal functions
above it (`Inst.fnsOf`), meets its contract in constant time and returns
without secret residue (`verify128s_scrubbed`, …): its code is its code over
the stub `KeyGen.stubFns`, whose `thash4` is empty, with `T`'s where it calls
it (`Fill`), so the kernel evaluates what the cleanup needs of the stub
(`scrubFSide`: its frames and calls within 64 bytes, no indirect call, no
MMX) once for each parameter set, and `T` states what it needs of its own
code, within 28 bytes (`Thash4Impl.sideMax`). Its postcondition reads no
memory on return (`verifyOut`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.VerifyTop

open VG VG.X86 VG.X86.Scrub
open VG.Spec.SlhDsa

/-- The names of `verify`'s own functions, for the parameter set named `set` and `T`. -/
abbrev vfnsOf {φ : Family} {n : Nat} (T : Thash4Impl φ n) (set : String) : Impl.SlhDsa.X86.Verify.VFns :=
  Impl.SlhDsa.X86.Verify.VFns.ofVariant set T.sfx

theorem verifyOut (p : Params) (stack : Nat) :
    PostOut (verifyContract p X86.abi stack) ((verifySig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [_, _, _, _, _, _, _, _], _ => exact h

/-- The contract reads the memory only within the buffers. -/
theorem verify_local (p : Params) {M : ISA} (A : Abi M) : LocalContract A (verifySig p) fun n => verifyContract p A n := by
  entry_local [verifySig]

/-- `vg_slhdsa_shake_*_verify` as emitted, from `forsPk`'s and `xmssPk`'s `Verified`. -/
theorem verify_scrubbed_of {p : Params} (hP : PS3 p) (module name : String) {f : Impl.SlhDsa.X86.Shake.Fns}
    {g : Impl.SlhDsa.X86.Verify.VFns} {stk : Nat} (hstk : stk ≤ 64)
    (hvF : Verified X86.target (Impl.SlhDsa.X86.Verify.forsPk p f) (forsPkContract p stk))
    (hspF : NoSp (Impl.SlhDsa.X86.Verify.forsPk p f)) (hsuF : stackUse (Impl.SlhDsa.X86.Verify.forsPk p f) ≤ stk)
    (hvX : Verified X86.target (Impl.SlhDsa.X86.Verify.xmssPk p f) (xmssPkContract p stk))
    (hspX : NoSp (Impl.SlhDsa.X86.Verify.xmssPk p f)) (hsuX : stackUse (Impl.SlhDsa.X86.Verify.xmssPk p f) ≤ stk)
    (hfpF : noFp (Impl.SlhDsa.X86.Verify.forsPk p f) = true) (hfpX : noFp (Impl.SlhDsa.X86.Verify.xmssPk p f) = true)
    (hs : scrubFSide (Impl.SlhDsa.X86.Verify.verify p f g) [] 92 = true) :
    VerifiedScrubbed X86.target (Impl.SlhDsa.X86.Fn.verify p f g) (verifyContract p X86.abi (92 + 48)) 32 :=
  framedWipedOf (verify_local p X86.abi) (by rcases hP with rfl | rfl | rfl <;> x86_frame_sat)
    (hc := (Frameable.of_scrub hs (writesSp_of_noSp (verify_nosp hP hspF hspX))).scrubAll _) (hm := rfl) (hp := rfl) <|
  verifiedScrubbedAll (api := verifyApi p module name)
    { code := Impl.SlhDsa.X86.Verify.verify p f g
      verified := verify_verified hP hstk hvF hspF hsuF hvX hspX hsuX hfpF hfpX
      spSafe := writesSp_of_noSp (verify_nosp hP hspF hspX) }
    (by exact verifyOut p _) hs

/-- The code as emitted never writes `esp` itself. -/
theorem verifyFn_spSafe {p : Params} (hP : PS3 p) {f : Impl.SlhDsa.X86.Shake.Fns}
    {g : Impl.SlhDsa.X86.Verify.VFns} (hspF : NoSp (Impl.SlhDsa.X86.Verify.forsPk p f))
    (hspX : NoSp (Impl.SlhDsa.X86.Verify.xmssPk p f)) :
    (Impl.SlhDsa.X86.Fn.verify p f g).all (fun i => !isa.writesSp i) = true :=
  X86.Scrub.framedWiped_spSafe <| scrubAll_spSafe (writesSp_of_noSp (verify_nosp hP hspF hspX))

/-! ## Over any `thash4` -/

/-- `verify`'s own functions in the stub, by names of its own. -/
def stubG : Impl.SlhDsa.X86.Verify.VFns := ⟨"fp", "xp"⟩

/-- Verification over the stub, whose cleanup's side condition the kernel
evaluates (`sideV128s`, …). -/
def stubV128s : Prog isa := Impl.SlhDsa.X86.Verify.verify shake_128s KeyGen.stubFns stubG
def stubV128f : Prog isa := Impl.SlhDsa.X86.Verify.verify shake_128f KeyGen.stubFns stubG
def stubV256s : Prog isa := Impl.SlhDsa.X86.Verify.verify shake_256s KeyGen.stubFns stubG

theorem sideV128s : scrubFSide stubV128s [] 64 = true := by lit_decide
theorem sideV128f : scrubFSide stubV128f [] 64 = true := by lit_decide
theorem sideV256s : scrubFSide stubV256s [] 64 = true := by lit_decide

/-- What the cleanup needs of verification's code over `T`, from the stub's. -/
theorem verify_side {p : Params} (hp : PS3 p) (T : Thash4Impl p.family p.n) (set : String) :
    scrubFSide (Impl.SlhDsa.X86.Verify.verify p (Inst.fnsOf p T set) (vfnsOf T set)) [] 92 = true := by
  have hT := KeyGen.side_of hp T
  rcases hp with rfl | rfl | rfl
  · exact scrubFSide_of_fill (n := 28) (m := 64) (a := stubV128s) (by unfold stubV128s; fill_calls) sideV128s
  · exact scrubFSide_of_fill (n := 28) (m := 64) (a := stubV128f) (by unfold stubV128f; fill_calls) sideV128f
  · exact scrubFSide_of_fill (n := 28) (m := 64) (a := stubV256s) (by unfold stubV256s; fill_calls) sideV256s

/-- `vg_slhdsa_shake_*_verify` as emitted, over any implementation `T` of
`thash4`, meets its contract in constant time and returns without secret
residue. -/
theorem verify_scrubbed {p : Params} (hp : PS3 p) (T : Thash4Impl p.family p.n) (module name set : String) :
    VerifiedScrubbed X86.target (Impl.SlhDsa.X86.Fn.verify p (Inst.fnsOf p T set) (vfnsOf T set))
      ((verifyApi p module name).contract X86.abi (92 + 48)) 32 := by
  have := Inst.stack_le hp T
  exact verify_scrubbed_of hp module name (stk := T.stack + 36) (by omega) (Inst.forsPk_verified hp T set)
    (Inst.forsPk_nosp T set) (Inst.forsPk_stackUse T set) (Inst.xmssPk_verified hp T set)
    (Inst.xmssPk_nosp T set) (Inst.xmssPk_stackUse T set) (Inst.forsPk_fp T set) (Inst.xmssPk_fp T set)
    (verify_side hp T set)

theorem verify_spSafeFn {p : Params} (hp : PS3 p) (T : Thash4Impl p.family p.n) (set : String) :
    (Impl.SlhDsa.X86.Fn.verify p (Inst.fnsOf p T set) (vfnsOf T set)).all (fun i => !isa.writesSp i) = true :=
  verifyFn_spSafe hp (Inst.forsPk_nosp T set) (Inst.xmssPk_nosp T set)

/-! The parameter sets, as their registrations name them. -/

theorem verify128s_scrubbed (T : Thash4Impl .shake 16) :
    VerifiedScrubbed X86.target (Impl.SlhDsa.X86.Fn.verify shake_128s (Inst.fnsOf shake_128s T "128s")
      (vfnsOf T "128s")) (verifyShake_128sApi.contract X86.abi (92 + 48)) 32 :=
  verify_scrubbed (.inl rfl) T "slhdsa_shake_128s" "SLH-DSA-SHAKE-128s" "128s"

theorem verify128s_spSafe (T : Thash4Impl .shake 16) :
    (Impl.SlhDsa.X86.Fn.verify shake_128s (Inst.fnsOf shake_128s T "128s") (vfnsOf T "128s")).all
      (fun i => !isa.writesSp i) = true :=
  verify_spSafeFn (.inl rfl) T "128s"

theorem verify128f_scrubbed (T : Thash4Impl .shake 16) :
    VerifiedScrubbed X86.target (Impl.SlhDsa.X86.Fn.verify shake_128f (Inst.fnsOf shake_128f T "128f")
      (vfnsOf T "128f")) (verifyShake_128fApi.contract X86.abi (92 + 48)) 32 :=
  verify_scrubbed (.inr (.inl rfl)) T "slhdsa_shake_128f" "SLH-DSA-SHAKE-128f" "128f"

theorem verify128f_spSafe (T : Thash4Impl .shake 16) :
    (Impl.SlhDsa.X86.Fn.verify shake_128f (Inst.fnsOf shake_128f T "128f") (vfnsOf T "128f")).all
      (fun i => !isa.writesSp i) = true :=
  verify_spSafeFn (.inr (.inl rfl)) T "128f"

theorem verify256s_scrubbed (T : Thash4Impl .shake 32) :
    VerifiedScrubbed X86.target (Impl.SlhDsa.X86.Fn.verify shake_256s (Inst.fnsOf shake_256s T "256s")
      (vfnsOf T "256s")) (verifyShake_256sApi.contract X86.abi (92 + 48)) 32 :=
  verify_scrubbed (.inr (.inr rfl)) T "slhdsa_shake_256s" "SLH-DSA-SHAKE-256s" "256s"

theorem verify256s_spSafe (T : Thash4Impl .shake 32) :
    (Impl.SlhDsa.X86.Fn.verify shake_256s (Inst.fnsOf shake_256s T "256s") (vfnsOf T "256s")).all
      (fun i => !isa.writesSp i) = true :=
  verify_spSafeFn (.inr (.inr rfl)) T "256s"

end VG.Proof.SlhDsa.X86.VerifyTop
