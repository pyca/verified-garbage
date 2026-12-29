module

public import VerifiedGarbage.Impl.Hmac.Stream.Arm
public import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
public import VerifiedGarbage.Proof.Framework.Arm.StackScratch
public import VerifiedGarbage.Proof.Hmac.Stream.Arm.CodeOk
public import VerifiedGarbage.Proof.Pbkdf2.Contract
public import VerifiedGarbage.Proof.Pbkdf2.Scratch
public import VerifiedGarbage.Proof.Pbkdf2.Whole.Arm.Instances
public import VerifiedGarbage.Proof.Pbkdf2.Whole.Arm.Sha224
public import VerifiedGarbage.Proof.Pbkdf2.Whole.Arm.Sha256
public import VerifiedGarbage.Spec.Pbkdf2.Generic
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Pbkdf2.Scratch
import VerifiedGarbage.Proof.Sha256.Stream
meta import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
meta import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Hmac.Stream.Arm.CodeOk
meta import VerifiedGarbage.Proof.Pbkdf2.Whole.Arm.Instances
meta import VerifiedGarbage.Proof.Pbkdf2.Whole.Arm.Sha224
meta import VerifiedGarbage.Proof.Pbkdf2.Whole.Arm.Sha256
meta import VerifiedGarbage.Proof.Sha256.Stream

/-!
# PBKDF2 on ARMv7, with its working space on the stack

`vg_pbkdf2_hmac_<hash>` runs its `_scratch` form (`Instances.lean`,
`Sha256.lean`, `Sha224.lean`) in a frame that allocates the working space and
copies its three arguments passed on the stack (`c`, `out`, `out_len`)
(`Verified.stackScratch`): `pbkFramed`, for any instance, from the locality
of PBKDF2's pre- and postcondition (`Proof/Pbkdf2/Scratch.lean`). The frame
is `pbkFrame I` bytes: the working space, the copied arguments and the saved
registers, rounded up to a multiple of 32 bytes, which an ARM immediate
encodes. `pbkFrameSat` satisfies the precondition of the contract without
the working space.
-/

@[expose] public section

namespace VG.Proof.Pbkdf2.Whole.Arm

open VG.Arm

export VG.Impl.Hmac.Stream.Arm (pbkFrame)

theorem pbkFramed {I : Spec.Hmac.Instance} {c : Prog isa} {bytes : Nat}
    (h : Verified Arm.target c (Proof.Pbkdf2.Instance.pbkdf2ScratchContract I Arm.abi 24))
    (hsat : ∃ s, (I.pbkdf2Contract Arm.abi (24 + bytes)).pre s)
    (hb : Fits 3 bytes .u64 I.pbkdf2Scratch := by decide) :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratch bytes 3 c)
      (I.pbkdf2Contract Arm.abi (24 + bytes)) :=
  Arm.Verified.stackScratch (sig := Spec.Pbkdf2.pbkdf2Sig) (nm := "scratch") (e := .u64)
    (n := I.pbkdf2Scratch) (pre := Spec.Pbkdf2.pbkdf2Pre I.S Arm.abi.ptrBits)
    (post := Spec.Pbkdf2.pbkdf2Post I.S Arm.abi.ptrBits) (wa := true) (stack := 24) (m := 3) h
    rfl rfl rfl hb
    (Pbkdf2.pbkdf2Pre_local I.S _) (Pbkdf2.pbkdf2Post_local I.S _)
    (fun vs mm m₁ m₂ r hl _ hb h => Pbkdf2.pbkdf2PostOut_local I.S _ vs mm m₁ m₂ r hl hb h) hsat

/-- A state satisfying `pbkdf2`'s precondition without the working space: an
empty password, salt and output, and `c = 1`; the stack arguments `1, 0x1200,
0` are at `0x8000`. -/
def pbkFrameSat : State where
  gpr r := match r with
    | .r0 => 0x1000 | .r2 => 0x1100
    | _ => 0
  sp := 0x8000
  n := false
  z := false
  c := false
  v := false
  mem a := if a = 0x8000 then 0x01 else if a = 0x8005 then 0x12 else 0
  rd := [⟨0x1000, 0⟩, ⟨0x1100, 0⟩, ⟨0x8000, 12⟩]
  wr := [⟨0x1200, 0⟩]

theorem md5_pbkFrameSat :
    ∃ s, (Spec.Hmac.md5I.pbkdf2Contract Arm.abi (24 + pbkFrame Spec.Hmac.md5I)).pre s := by
  implies_sat [Spec.Hmac.Instance.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Sig,
      Spec.Pbkdf2.pbkdf2Pre, Spec.Pbkdf2.pbkdf2Post, Spec.Hmac.Instance.pbkdf2Scratch, Spec.Hmac.md5I,
      Spec.Hmac.md5S, Spec.Hmac.md5, pbkFrame, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
      Arm.State.addr]
    [pbkFrameSat, Arm.stackArg, Arm.stackArgAddr, Mem.readW, Mem.read]
    using pbkFrameSat

theorem sha1_pbkFrameSat :
    ∃ s, (Spec.Hmac.sha1I.pbkdf2Contract Arm.abi (24 + pbkFrame Spec.Hmac.sha1I)).pre s := by
  implies_sat [Spec.Hmac.Instance.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Sig,
      Spec.Pbkdf2.pbkdf2Pre, Spec.Pbkdf2.pbkdf2Post, Spec.Hmac.Instance.pbkdf2Scratch, Spec.Hmac.sha1I,
      Spec.Hmac.sha1S, Spec.Hmac.sha1, pbkFrame, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
      Arm.State.addr]
    [pbkFrameSat, Arm.stackArg, Arm.stackArgAddr, Mem.readW, Mem.read]
    using pbkFrameSat

theorem sha224_pbkFrameSat :
    ∃ s, (Spec.Hmac.sha224I.pbkdf2Contract Arm.abi (24 + pbkFrame Spec.Hmac.sha224I)).pre s := by
  implies_sat [Spec.Hmac.Instance.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Sig,
      Spec.Pbkdf2.pbkdf2Pre, Spec.Pbkdf2.pbkdf2Post, Spec.Hmac.Instance.pbkdf2Scratch, Spec.Hmac.sha224I,
      Spec.Hmac.sha224S, Spec.Hmac.sha224, pbkFrame, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
      Arm.State.addr]
    [pbkFrameSat, Arm.stackArg, Arm.stackArgAddr, Mem.readW, Mem.read]
    using pbkFrameSat

theorem sha256_pbkFrameSat :
    ∃ s, (Spec.Hmac.sha256I.pbkdf2Contract Arm.abi (24 + pbkFrame Spec.Hmac.sha256I)).pre s := by
  implies_sat [Spec.Hmac.Instance.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Sig,
      Spec.Pbkdf2.pbkdf2Pre, Spec.Pbkdf2.pbkdf2Post, Spec.Hmac.Instance.pbkdf2Scratch, Spec.Hmac.sha256I,
      Spec.Hmac.sha256S, Spec.Hmac.sha256, pbkFrame, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
      Arm.State.addr]
    [pbkFrameSat, Arm.stackArg, Arm.stackArgAddr, Mem.readW, Mem.read]
    using pbkFrameSat

theorem sha384_pbkFrameSat :
    ∃ s, (Spec.Hmac.sha384I.pbkdf2Contract Arm.abi (24 + pbkFrame Spec.Hmac.sha384I)).pre s := by
  implies_sat [Spec.Hmac.Instance.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Sig,
      Spec.Pbkdf2.pbkdf2Pre, Spec.Pbkdf2.pbkdf2Post, Spec.Hmac.Instance.pbkdf2Scratch, Spec.Hmac.sha384I,
      Spec.Hmac.sha384S, Spec.Hmac.sha384, pbkFrame, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
      Arm.State.addr]
    [pbkFrameSat, Arm.stackArg, Arm.stackArgAddr, Mem.readW, Mem.read]
    using pbkFrameSat

theorem sha512_pbkFrameSat :
    ∃ s, (Spec.Hmac.sha512I.pbkdf2Contract Arm.abi (24 + pbkFrame Spec.Hmac.sha512I)).pre s := by
  implies_sat [Spec.Hmac.Instance.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Sig,
      Spec.Pbkdf2.pbkdf2Pre, Spec.Pbkdf2.pbkdf2Post, Spec.Hmac.Instance.pbkdf2Scratch, Spec.Hmac.sha512I,
      Spec.Hmac.sha512S, Spec.Hmac.sha512, pbkFrame, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
      Arm.State.addr]
    [pbkFrameSat, Arm.stackArg, Arm.stackArgAddr, Mem.readW, Mem.read]
    using pbkFrameSat

theorem sha512_224_pbkFrameSat :
    ∃ s, (Spec.Hmac.sha512_224I.pbkdf2Contract Arm.abi (24 + pbkFrame Spec.Hmac.sha512_224I)).pre s := by
  implies_sat [Spec.Hmac.Instance.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Sig,
      Spec.Pbkdf2.pbkdf2Pre, Spec.Pbkdf2.pbkdf2Post, Spec.Hmac.Instance.pbkdf2Scratch, Spec.Hmac.sha512_224I,
      Spec.Hmac.sha512_224S, Spec.Hmac.sha512_224, pbkFrame, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
      Arm.State.addr]
    [pbkFrameSat, Arm.stackArg, Arm.stackArgAddr, Mem.readW, Mem.read]
    using pbkFrameSat

theorem sha512_256_pbkFrameSat :
    ∃ s, (Spec.Hmac.sha512_256I.pbkdf2Contract Arm.abi (24 + pbkFrame Spec.Hmac.sha512_256I)).pre s := by
  implies_sat [Spec.Hmac.Instance.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Sig,
      Spec.Pbkdf2.pbkdf2Pre, Spec.Pbkdf2.pbkdf2Post, Spec.Hmac.Instance.pbkdf2Scratch, Spec.Hmac.sha512_256I,
      Spec.Hmac.sha512_256S, Spec.Hmac.sha512_256, pbkFrame, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
      Arm.State.addr]
    [pbkFrameSat, Arm.stackArg, Arm.stackArgAddr, Mem.readW, Mem.read]
    using pbkFrameSat

end VG.Proof.Pbkdf2.Whole.Arm

end

/-!
# PBKDF2-HMAC on ARMv7, as emitted

`vg_pbkdf2_hmac_<hash>` runs in a frame that holds its working space
(`Frame.lean`), and the functions it calls push registers below it: its
frames use the working space's bytes and 16 more (`armStack`), within the
`24 + pbkFrame I` its contract reserves, which follows from what the hash
function's own code gives (`MdOk`, `Proof/Hmac/Stream/Arm/CodeOk.lean`).
That is no frame size of the model (`FrameOk`), so its contract reserves the
next one (`Arm.Scrub.Verified.stack_le`), of 8 bytes more, and its cleanup
wipes that many bytes below the stack pointer, then sets the registers a
callee may change and the flags to constants (`Impl.Pbkdf2.Whole.Arm.Fn`).
Its postcondition reads the memory on return only within `out`
(`pbkdf2OutArm`), as on RISC-V (`Proof/Pbkdf2/Whole/RISCV64/Scrub.lean`).
`Fn` below states that each returns without secret residue
(`Arm.Scrub.verifiedScrubbedAll`), which its registration binds.
-/

@[expose] public section

namespace VG.Proof.Pbkdf2.Whole.Arm.Scrub

open VG VG.Arm VG.Arm.Scrub VG.Arm.FrameStack

/-- PBKDF2's postcondition reads the memory on return only within `out`, the
derived key's bytes. -/
theorem pbkdf2OutArm (I : Spec.Hmac.Instance) (stack : Nat) :
    PostOut (I.pbkdf2Contract abi stack) (Spec.Pbkdf2.pbkdf2Sig.retBits 32) := by
  unfold Spec.Hmac.Instance.pbkdf2Contract Spec.Pbkdf2.pbkdf2Contract
  exact postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨pw, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 6) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨pwLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨salt, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨saltLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨c, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨out, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨outLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
    simp only [Spec.Pbkdf2.pbkdf2Sig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
    have ho : ∀ i < outLen.toNat, m₂ (out + BitVec.ofNat 64 i) = m₁ (out + BitVec.ofNat 64 i) :=
      fun i hi => (hb.2.2 _ (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi]))).symm
    change Curry.apply [ArgWord.addr, ArgWord.int 32, ArgWord.addr, ArgWord.int 32, ArgWord.int 32,
      ArgWord.addr, ArgWord.int 32] (Spec.Pbkdf2.pbkdf2Post I.S 32) _ m m₁ r at h
    change Curry.apply [ArgWord.addr, ArgWord.int 32, ArgWord.addr, ArgWord.int 32, ArgWord.int 32,
      ArgWord.addr, ArgWord.int 32] (Spec.Pbkdf2.pbkdf2Post I.S 32) _ m m₂ r
    dsimp only [Curry.apply, Spec.Pbkdf2.pbkdf2Post, ArgWord.ofRaw] at h ⊢
    rw [Sha256.Stream.bytesAt_congr fun i hi => ho i (by
      rw [BitVec.toNat_setWidth] at hi; have := Nat.mod_le outLen.toNat (2 ^ 32); omega_using [hi])]
    exact h

/-! ## The stacks of the registrations

`24 + pbkFrame I` rounded up to a frame size of the model: 1088 for MD5,
1184 for SHA-1, 1664 for SHA-224 and SHA-256, 3488 for SHA-384, SHA-512 and
its truncations. A state satisfies the precondition with them, as with the
fewer bytes (`Frame.lean`). -/

theorem md5_satArm : ∃ s, (Spec.Hmac.md5I.pbkdf2Contract abi 1088).pre s := by
  implies_sat [Spec.Hmac.Instance.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Sig,
      Spec.Pbkdf2.pbkdf2Pre, Spec.Pbkdf2.pbkdf2Post, Spec.Hmac.md5I,
      Spec.Hmac.md5S, Spec.Hmac.md5, abi, argRegs, reduceClassify, Loc.val, State.addr]
    [pbkFrameSat, stackArg, stackArgAddr, Mem.readW, Mem.read]
    using pbkFrameSat

theorem sha1_satArm : ∃ s, (Spec.Hmac.sha1I.pbkdf2Contract abi 1184).pre s := by
  implies_sat [Spec.Hmac.Instance.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Sig,
      Spec.Pbkdf2.pbkdf2Pre, Spec.Pbkdf2.pbkdf2Post, Spec.Hmac.sha1I,
      Spec.Hmac.sha1S, Spec.Hmac.sha1, abi, argRegs, reduceClassify, Loc.val, State.addr]
    [pbkFrameSat, stackArg, stackArgAddr, Mem.readW, Mem.read]
    using pbkFrameSat

theorem sha224_satArm : ∃ s, (Spec.Hmac.sha224I.pbkdf2Contract abi 1664).pre s := by
  implies_sat [Spec.Hmac.Instance.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Sig,
      Spec.Pbkdf2.pbkdf2Pre, Spec.Pbkdf2.pbkdf2Post, Spec.Hmac.sha224I,
      Spec.Hmac.sha224S, Spec.Hmac.sha224, abi, argRegs, reduceClassify, Loc.val, State.addr]
    [pbkFrameSat, stackArg, stackArgAddr, Mem.readW, Mem.read]
    using pbkFrameSat

theorem sha256_satArm : ∃ s, (Spec.Hmac.sha256I.pbkdf2Contract abi 1664).pre s := by
  implies_sat [Spec.Hmac.Instance.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Sig,
      Spec.Pbkdf2.pbkdf2Pre, Spec.Pbkdf2.pbkdf2Post, Spec.Hmac.sha256I,
      Spec.Hmac.sha256S, Spec.Hmac.sha256, abi, argRegs, reduceClassify, Loc.val, State.addr]
    [pbkFrameSat, stackArg, stackArgAddr, Mem.readW, Mem.read]
    using pbkFrameSat

theorem sha384_satArm : ∃ s, (Spec.Hmac.sha384I.pbkdf2Contract abi 3488).pre s := by
  implies_sat [Spec.Hmac.Instance.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Sig,
      Spec.Pbkdf2.pbkdf2Pre, Spec.Pbkdf2.pbkdf2Post, Spec.Hmac.sha384I,
      Spec.Hmac.sha384S, Spec.Hmac.sha384, abi, argRegs, reduceClassify, Loc.val, State.addr]
    [pbkFrameSat, stackArg, stackArgAddr, Mem.readW, Mem.read]
    using pbkFrameSat

theorem sha512_satArm : ∃ s, (Spec.Hmac.sha512I.pbkdf2Contract abi 3488).pre s := by
  implies_sat [Spec.Hmac.Instance.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Sig,
      Spec.Pbkdf2.pbkdf2Pre, Spec.Pbkdf2.pbkdf2Post, Spec.Hmac.sha512I,
      Spec.Hmac.sha512S, Spec.Hmac.sha512, abi, argRegs, reduceClassify, Loc.val, State.addr]
    [pbkFrameSat, stackArg, stackArgAddr, Mem.readW, Mem.read]
    using pbkFrameSat

theorem sha512_224_satArm : ∃ s, (Spec.Hmac.sha512_224I.pbkdf2Contract abi 3488).pre s := by
  implies_sat [Spec.Hmac.Instance.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Sig,
      Spec.Pbkdf2.pbkdf2Pre, Spec.Pbkdf2.pbkdf2Post, Spec.Hmac.sha512_224I,
      Spec.Hmac.sha512_224S, Spec.Hmac.sha512_224, abi, argRegs, reduceClassify, Loc.val, State.addr]
    [pbkFrameSat, stackArg, stackArgAddr, Mem.readW, Mem.read]
    using pbkFrameSat

theorem sha512_256_satArm : ∃ s, (Spec.Hmac.sha512_256I.pbkdf2Contract abi 3488).pre s := by
  implies_sat [Spec.Hmac.Instance.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Sig,
      Spec.Pbkdf2.pbkdf2Pre, Spec.Pbkdf2.pbkdf2Post, Spec.Hmac.sha512_256I,
      Spec.Hmac.sha512_256S, Spec.Hmac.sha512_256, abi, argRegs, reduceClassify, Loc.val, State.addr]
    [pbkFrameSat, stackArg, stackArgAddr, Mem.readW, Mem.read]
    using pbkFrameSat

/-- `vg_pbkdf2_hmac_<hash>`'s code, verified with `24 + pbkFrame I` bytes of
stack, then with `n` bytes, a frame size of the model, if its precondition is
satisfiable with them. -/
theorem verifiedArm {I : Spec.Hmac.Instance} {F : Impl.Pbkdf2.Whole.Arm.Fns} {n : Nat}
    (hv : Verified target (Impl.Hmac.Stream.Arm.pbkdf2Code I F) (I.pbkdf2Contract abi (24 + pbkFrame I)))
    (hle : 24 + pbkFrame I ≤ n) (hsat : ∃ s, (I.pbkdf2Contract abi n).pre s) :
    Verified target (Impl.Hmac.Stream.Arm.pbkdf2Code I F) (I.pbkdf2Contract abi n) :=
  Verified.stack_le (sig := Spec.Pbkdf2.pbkdf2Sig)
    (pre := Spec.Pbkdf2.pbkdf2Pre I.S abi.ptrBits) (post := Spec.Pbkdf2.pbkdf2Post I.S abi.ptrBits)
    (wa := true) (leak := none) hle hv hsat

end VG.Proof.Pbkdf2.Whole.Arm.Scrub

namespace VG.Proof.Pbkdf2.Whole.Arm.Fn

open VG VG.Arm VG.Arm.Scrub VG.Proof.Hmac.Stream.Arm VG.Proof.Pbkdf2.Whole.Arm.Scrub VG.Arm.Rec

/-- `vg_pbkdf2_hmac_md5`. -/
theorem md5 : VerifiedScrubbed target Impl.Pbkdf2.Whole.Arm.Fn.md5 (Spec.Hmac.md5I.pbkdf2Contract abi (1088 + 24)) 0 :=
  framedAll (api := Spec.Hmac.md5I.pbkdf2Api)
    { code := Impl.Hmac.Stream.Arm.pbkdf2Code Spec.Hmac.md5I md5F
      verified := verifiedArm (pbkFramed Whole.Arm.md5 md5_pbkFrameSat) (by decide) md5_satArm
      spSafe := spSafe_any _ }
    (pbkdf2OutArm _ _) (scrubSideF_of (md5_mdOk.pbkdf2Code_ok _ (by decide)) (by decide) _) (Proof.Pbkdf2.pbkdf2_local abi Spec.Hmac.md5I)

/-- `vg_pbkdf2_hmac_sha1`. -/
theorem sha1 : VerifiedScrubbed target Impl.Pbkdf2.Whole.Arm.Fn.sha1 (Spec.Hmac.sha1I.pbkdf2Contract abi (1184 + 24)) 0 :=
  framedAll (api := Spec.Hmac.sha1I.pbkdf2Api)
    { code := Impl.Hmac.Stream.Arm.pbkdf2Code Spec.Hmac.sha1I sha1F
      verified := verifiedArm (pbkFramed Whole.Arm.sha1 sha1_pbkFrameSat) (by decide) sha1_satArm
      spSafe := spSafe_any _ }
    (pbkdf2OutArm _ _) (scrubSideF_of (sha1_mdOk.pbkdf2Code_ok _ (by decide)) (by decide) _) (Proof.Pbkdf2.pbkdf2_local abi Spec.Hmac.sha1I)

/-- `vg_pbkdf2_hmac_sha224`. -/
theorem sha224 : VerifiedScrubbed target Impl.Pbkdf2.Whole.Arm.Fn.sha224 (Spec.Hmac.sha224I.pbkdf2Contract abi (1664 + 24)) 0 :=
  framedAll (api := Spec.Hmac.sha224I.pbkdf2Api)
    { code := Impl.Hmac.Stream.Arm.pbkdf2Code Spec.Hmac.sha224I sha224F
      verified := verifiedArm (pbkFramed Whole.Arm.sha224 sha224_pbkFrameSat) (by decide) sha224_satArm
      spSafe := spSafe_any _ }
    (pbkdf2OutArm _ _) (scrubSideF_of (sha224_mdOk.pbkdf2Code_ok _ (by decide)) (by decide) _) (Proof.Pbkdf2.pbkdf2_local abi Spec.Hmac.sha224I)

/-- `vg_pbkdf2_hmac_sha256`. -/
theorem sha256 : VerifiedScrubbed target Impl.Pbkdf2.Whole.Arm.Fn.sha256 (Spec.Hmac.sha256I.pbkdf2Contract abi (1664 + 24)) 0 :=
  framedAll (api := Spec.Hmac.sha256I.pbkdf2Api)
    { code := Impl.Hmac.Stream.Arm.pbkdf2Code Spec.Hmac.sha256I sha256F
      verified := verifiedArm (pbkFramed Whole.Arm.sha256 sha256_pbkFrameSat) (by decide) sha256_satArm
      spSafe := spSafe_any _ }
    (pbkdf2OutArm _ _) (scrubSideF_of (sha256_mdOk.pbkdf2Code_ok _ (by decide)) (by decide) _) (Proof.Pbkdf2.pbkdf2_local abi Spec.Hmac.sha256I)

/-- `vg_pbkdf2_hmac_sha384`. -/
theorem sha384 : VerifiedScrubbed target Impl.Pbkdf2.Whole.Arm.Fn.sha384 (Spec.Hmac.sha384I.pbkdf2Contract abi (3488 + 24)) 0 :=
  framedAll (api := Spec.Hmac.sha384I.pbkdf2Api)
    { code := Impl.Hmac.Stream.Arm.pbkdf2Code Spec.Hmac.sha384I sha384F
      verified := verifiedArm (pbkFramed Whole.Arm.sha384 sha384_pbkFrameSat) (by decide) sha384_satArm
      spSafe := spSafe_any _ }
    (pbkdf2OutArm _ _) (scrubSideF_of ((sha512_mdOk _ _ _).pbkdf2Code_ok _ (by decide)) (by decide) _) (Proof.Pbkdf2.pbkdf2_local abi Spec.Hmac.sha384I)

/-- `vg_pbkdf2_hmac_sha512`. -/
theorem sha512 : VerifiedScrubbed target Impl.Pbkdf2.Whole.Arm.Fn.sha512 (Spec.Hmac.sha512I.pbkdf2Contract abi (3488 + 24)) 0 :=
  framedAll (api := Spec.Hmac.sha512I.pbkdf2Api)
    { code := Impl.Hmac.Stream.Arm.pbkdf2Code Spec.Hmac.sha512I sha512F
      verified := verifiedArm (pbkFramed Whole.Arm.sha512 sha512_pbkFrameSat) (by decide) sha512_satArm
      spSafe := spSafe_any _ }
    (pbkdf2OutArm _ _) (scrubSideF_of ((sha512_mdOk _ _ _).pbkdf2Code_ok _ (by decide)) (by decide) _) (Proof.Pbkdf2.pbkdf2_local abi Spec.Hmac.sha512I)

/-- `vg_pbkdf2_hmac_sha512_224`. -/
theorem sha512_224 : VerifiedScrubbed target Impl.Pbkdf2.Whole.Arm.Fn.sha512_224 (Spec.Hmac.sha512_224I.pbkdf2Contract abi (3488 + 24)) 0 :=
  framedAll (api := Spec.Hmac.sha512_224I.pbkdf2Api)
    { code := Impl.Hmac.Stream.Arm.pbkdf2Code Spec.Hmac.sha512_224I sha512_224F
      verified := verifiedArm (pbkFramed Whole.Arm.sha512_224 sha512_224_pbkFrameSat) (by decide) sha512_224_satArm
      spSafe := spSafe_any _ }
    (pbkdf2OutArm _ _) (scrubSideF_of ((sha512_mdOk _ _ _).pbkdf2Code_ok _ (by decide)) (by decide) _) (Proof.Pbkdf2.pbkdf2_local abi Spec.Hmac.sha512_224I)

/-- `vg_pbkdf2_hmac_sha512_256`. -/
theorem sha512_256 : VerifiedScrubbed target Impl.Pbkdf2.Whole.Arm.Fn.sha512_256 (Spec.Hmac.sha512_256I.pbkdf2Contract abi (3488 + 24)) 0 :=
  framedAll (api := Spec.Hmac.sha512_256I.pbkdf2Api)
    { code := Impl.Hmac.Stream.Arm.pbkdf2Code Spec.Hmac.sha512_256I sha512_256F
      verified := verifiedArm (pbkFramed Whole.Arm.sha512_256 sha512_256_pbkFrameSat) (by decide) sha512_256_satArm
      spSafe := spSafe_any _ }
    (pbkdf2OutArm _ _) (scrubSideF_of ((sha512_mdOk _ _ _).pbkdf2Code_ok _ (by decide)) (by decide) _) (Proof.Pbkdf2.pbkdf2_local abi Spec.Hmac.sha512_256I)

end VG.Proof.Pbkdf2.Whole.Arm.Fn
