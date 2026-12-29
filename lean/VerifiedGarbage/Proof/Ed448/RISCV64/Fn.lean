module

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Impl.Ed448.RISCV64.Fn
public import VerifiedGarbage.Proof.Ed448.Facts
public import VerifiedGarbage.Proof.Ed448.RISCV64.Whole.PublicKeyVerified
public import VerifiedGarbage.Proof.Ed448.RISCV64.Whole.SignCT
public import VerifiedGarbage.Proof.Ed448.RISCV64.Whole.SignNonce
public import VerifiedGarbage.Proof.Ed448.RISCV64.Whole.VerifyVerified
public import VerifiedGarbage.Proof.Ed448.Ref
public import VerifiedGarbage.Proof.Ed448.WholeLocal
public import VerifiedGarbage.Proof.Framework.RISCV64.Scrub
public import VerifiedGarbage.Proof.Framework.RISCV64.ScrubProved
public import VerifiedGarbage.Proof.Framework.RISCV64.Taint
public import VerifiedGarbage.Proof.Framework.Scratch
public import VerifiedGarbage.Spec.Ed448.Contract
public import VerifiedGarbage.TCB.RISCV64.Isa
public import VerifiedGarbage.TCB.RISCV64.Target
import VerifiedGarbage.Proof.Ed448.RISCV64.Lit
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.RISCV64.StackScratchArgs
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.SigEval
import VerifiedGarbage.Proof.Framework.RISCV64.FramedScrub
import VerifiedGarbage.Proof.Framework.LitHidden

/-!
# Ed448 on RISC-V, without secret residue

The postconditions of `vg_ed448_public_key` and `vg_ed448_sign_cached` read
the memory on return only within their outputs, and that of
`vg_ed448_verify` not at all (`RISCV64.Scrub.PostOut`), as x86-64's
`Proof/Ed448/X86_64/Scrub.lean` proves them: each implementation, followed
by `Impl.Scrub.RISCV64.scrubTail` (`Impl.Ed448.RISCV64.Fn`,
`Proof/Ed448/RISCV64/Fn.lean`), returns with
the caller-saved registers cleared and the stack its frames used zeroed.
-/

@[expose] public section

namespace VG.Proof.Ed448.RISCV64.Scrub

open VG.RISCV64 VG.RISCV64.Scrub
open VG.Proof.Ed448.WholeLocal (bytesAt_congr)

variable (stack : Nat)

theorem publicKeyOut :
    PostOut (Spec.Ed448.publicKeyContract RISCV64.abi stack) (Spec.Ed448.publicKeySig.retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [o, sd, sc], _ =>
      simp only [Spec.Ed448.publicKeySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Spec.Ed448.bytesAt m₂ o 57 = _
      rw [bytesAt_congr hb.1]
      exact h

theorem signCachedOut :
    PostOut (Spec.Ed448.signCachedContract RISCV64.abi stack) (Spec.Ed448.signCachedSig.retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [o, sd, pk, ctx, cl, msg, len, sc], _ =>
      simp only [Spec.Ed448.signCachedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
      show Spec.Ed448.bytesAt m₂ o 114 = _
      rw [bytesAt_congr hb.1]
      exact h

theorem verifyOut :
    PostOut (Spec.Ed448.verifyContract RISCV64.abi stack) (Spec.Ed448.verifySig.retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen _ h => by
    match_len vs, hlen with
    | [_, _, _, _, _, _, _], _ => exact h

end VG.Proof.Ed448.RISCV64.Scrub

end

/-!
# `vg_ed448_sign_cached` on RISC-V, verified

The code meets `signCachedContract` with the frame as one more argument, on
the stack after the eight in registers (`Sig.scratchContract`), and 1168 bytes
of stack for the callees' frames: the proof against the contract's facts by
register (`signC`), which it implies, and a state satisfying it; and, in a
frame of 528 bytes that holds the frame argument's copy and the frame
(`Verified.stackScratchArgs`), the contract itself. The body zeroes the
frame's secrets itself before returning.
-/

@[expose] public section

namespace VG.Proof.Ed448.RISCV64.Whole

open VG VG.RISCV64 VG.Impl.Ed448.RISCV64.Whole
open VG.Spec.Ed448 (bytesAt)

/-- The contract by register: `SignPre`, as the contract's facts. -/
def signC : Contract isa where
  pre s :=
    (s.rd = [sdR s, pkR s, cxR s, msR s, aR s] ∧ s.wr = [oR s, scR s, fR s] ∧
      (oR s).Disjoint (sdR s) ∧ (oR s).Disjoint (pkR s) ∧ (oR s).Disjoint (cxR s) ∧ (oR s).Disjoint (msR s) ∧
      (oR s).Disjoint (scR s) ∧ (oR s).Disjoint (fR s) ∧
      (scR s).Disjoint (sdR s) ∧ (scR s).Disjoint (pkR s) ∧ (scR s).Disjoint (cxR s) ∧ (scR s).Disjoint (msR s) ∧
      (scR s).Disjoint (fR s) ∧
      (fR s).Disjoint (sdR s) ∧ (fR s).Disjoint (pkR s) ∧ (fR s).Disjoint (cxR s) ∧ (fR s).Disjoint (msR s) ∧
      (s.gpr .a7).toNat % 8 = 0 ∧ (sF s).toNat % 8 = 0 ∧ s.sp.toNat % 16 = 0 ∧ 1168 ≤ s.sp.toNat ∧
      (below s.sp 1168).Disjoint (oR s) ∧ (below s.sp 1168).Disjoint (sdR s) ∧ (below s.sp 1168).Disjoint (pkR s) ∧
      (below s.sp 1168).Disjoint (cxR s) ∧ (below s.sp 1168).Disjoint (msR s) ∧ (below s.sp 1168).Disjoint (scR s) ∧
      (below s.sp 1168).Disjoint (fR s) ∧
      bytesAt s.mem (s.gpr .a2) 57 = Spec.Ed448.publicKey (bytesAt s.mem (s.gpr .a1) 57)) ∧
    (s.gpr .a4).toNat ≤ 255
  post s s' := bytesAt s'.mem (s.gpr .a0) 114 = Spec.Ed448.sign (seedB s) (ctxB s) (msgB s)
  pub := SPub

theorem signC_pre {s : State} (hs : signC.pre s) : SignPre s := by
  obtain ⟨⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, al₁, al₂, al₃, r, t, u, v, w, x, y, z, pk⟩, cl⟩ := hs
  exact ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, al₁, al₂, al₃, r, t, u, v, w, x, y, z, pk, cl⟩

theorem sign_ok (hl : Proof.Ed448.BaseLadder2Ok) (s : State) (hs : signC.pre s) :
    ∃ t s', Exec isa signCached s t s' ∧ abiPreserved s s' ∧ signC.post s s' := by
  obtain ⟨t, s', he, hg, hsp, hra, hq⟩ := signCached_wp hl (signC_pre hs)
  exact ⟨t, s', he, ⟨hg, hsp, hra⟩, hq⟩

theorem sign_ct (hl : Proof.Ed448.BaseLadder2Ok) : ConstantTime isa signC.pre SPub signCached :=
  fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => signCached_ct hl s₁ s₂ t₁ t₂ s₁' s₂' (signC_pre h₁) (signC_pre h₂) hp e₁ e₂

/-- The stack argument of `signSat`, at `sp`, is zero. -/
theorem sat_arg : Mem.readW Proof.Ed448.WholeLocal.satMem 0x10000 64 = 0 := by
  have h : ∀ i < 64 / 8, Proof.Ed448.WholeLocal.satMem ((0x10000 : Addr) + BitVec.ofNat 64 i) =
      (fun _ => (0 : Byte)) ((0x10000 : Addr) + BitVec.ofNat 64 i) := by
    intro i hi
    have ha : ((0x10000 : Addr) + BitVec.ofNat 64 i).toNat = 0x10000 + i := by
      change (0x10000 + i % 2 ^ 64) % 2 ^ 64 = _; omega_using [hi]
    simp only [Proof.Ed448.WholeLocal.satMem, ha, show ¬ 0x10000 + i < 0x2100 by omega_using [],
      show ¬ 0x10000 + i < 0x2139 by omega_using [], ↓reduceIte]
  rw [Mem.readW_congr (m' := fun _ => (0 : Byte)) h]
  decide

/-- A state satisfying the precondition, with memory `m`: `F` at 0 (the stack argument, at `sp`, zero
in `m`), the seed and its public key at `0x2000` and `0x2100`. -/
def signSat (m : Mem) : State where
  gpr r := match r with
    | .a0 => 0x1000 | .a1 => 0x2000 | .a2 => 0x2100 | .a3 => 0x3000 | .a5 => 0x3100 | .a7 => 0x4000 | _ => 0
  sp := 0x10000
  mem := m
  rd := [⟨0x2000, 57⟩, ⟨0x2100, 57⟩, ⟨0x3000, 0⟩, ⟨0x3100, 0⟩, ⟨0x10000, 8⟩]
  wr := [⟨0x1000, 114⟩, ⟨0x4000, 8192⟩, ⟨0, 520⟩]

theorem signCached_verified (hl : Proof.Ed448.BaseLadder2Ok) :
    Verified RISCV64.target signCached (Sig.scratchContract RISCV64.abi Spec.Ed448.signCachedSig "frame" .u64 65
      (Proof.Ed448.WholeLocal.signCachedPre RISCV64.abi.ptrBits)
      (Proof.Ed448.WholeLocal.signCachedPost RISCV64.abi.ptrBits) true 1168) :=
  Verified.of_correct (sign_ok hl) (sign_ct hl)
    { pre := by
        sig_implies_pre [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app,
          Spec.Ed448.signCachedSig, Spec.Ed448.scratchWords, Proof.Ed448.WholeLocal.signCachedPre,
          Proof.Ed448.WholeLocal.signCachedPost, signC, sF, oR, sdR, pkR, cxR, msR, scR, fR, aR, RISCV64.abi, RISCV64.argRegs, stackArg, stackArgAddr,
          List.getD, List.range, List.range.loop]
      post := by
        sig_implies_post [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app,
          Spec.Ed448.signCachedSig, Spec.Ed448.scratchWords, Proof.Ed448.WholeLocal.signCachedPre,
          Proof.Ed448.WholeLocal.signCachedPost, signC, sF, oR, sdR, pkR, cxR, msR, scR, fR, aR, RISCV64.abi, RISCV64.argRegs, stackArg, stackArgAddr,
          List.getD, List.range, List.range.loop]
      pub := by
        sig_implies_pub [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app,
          Spec.Ed448.signCachedSig, Spec.Ed448.scratchWords, Proof.Ed448.WholeLocal.signCachedPre,
          Proof.Ed448.WholeLocal.signCachedPost, signC, SPub, sF, RISCV64.abi, RISCV64.argRegs, stackArg, stackArgAddr,
          List.getD, List.range, List.range.loop]
      sat := by
        obtain ⟨m, hm, hz⟩ : ∃ m : Mem, bytesAt m 0x2100 57 = Spec.Ed448.publicKey (bytesAt m 0x2000 57) ∧
            m.readW 0x10000 64 = 0 := ⟨_, Proof.Ed448.WholeLocal.sat_pk, sat_arg⟩
        have hz' : m.readW ((65536 : Addr) + 0#64) 64 = 0 := by
          rw [show (65536 : Addr) + 0#64 = 0x10000 by decide]; exact hz
        refine ⟨signSat m, ?_⟩
        sig_pre [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app,
          Spec.Ed448.signCachedSig, Spec.Ed448.scratchWords, Proof.Ed448.WholeLocal.signCachedPre,
          RISCV64.abi, RISCV64.argRegs, stackArg, stackArgAddr, List.getD, List.range, List.range.loop, signSat]
        sig_and_intros
        all_goals first
          | exact hm
          | rfl
          | decide
          | exact Region.disjoint_of_sep (by decide)
          | (rw [hz']; first | done | exact Region.disjoint_of_sep (by decide) | decide) }

/-- A state satisfying `vg_ed448_sign_cached`'s precondition, without the frame. -/
def signFrameSat (m : Mem) : State := { signSat m with
  rd := [⟨0x2000, 57⟩, ⟨0x2100, 57⟩, ⟨0x3000, 0⟩, ⟨0x3100, 0⟩], wr := [⟨0x1000, 114⟩, ⟨0x4000, 8192⟩] }

theorem signFrameSat_pre : ∃ s, (Spec.Ed448.signCachedContract RISCV64.abi (1168 + 528)).pre s := by
  obtain ⟨m, hm⟩ : ∃ m : Mem, bytesAt m 0x2100 57 = Spec.Ed448.publicKey (bytesAt m 0x2000 57) :=
    ⟨_, Proof.Ed448.WholeLocal.sat_pk⟩
  refine ⟨signFrameSat m, ?_⟩
  sig_pre [Spec.Ed448.signCachedContract, Spec.Ed448.signCachedSig, Spec.Ed448.scratchWords, RISCV64.abi,
    RISCV64.argRegs, signFrameSat, signSat]
  sig_and_intros
  all_goals first
    | exact hm
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)

/-- The same state, with the frame record's 16 more bytes of stack. -/
theorem signFrameSat_pre16 : ∃ s, (Spec.Ed448.signCachedContract RISCV64.abi (1696 + 16)).pre s := by
  obtain ⟨m, hm⟩ : ∃ m : Mem, bytesAt m 0x2100 57 = Spec.Ed448.publicKey (bytesAt m 0x2000 57) :=
    ⟨_, Proof.Ed448.WholeLocal.sat_pk⟩
  refine ⟨signFrameSat m, ?_⟩
  sig_pre [Spec.Ed448.signCachedContract, Spec.Ed448.signCachedSig, Spec.Ed448.scratchWords, RISCV64.abi,
    RISCV64.argRegs, signFrameSat, signSat]
  sig_and_intros
  all_goals first
    | exact hm
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)

/-- In its frame of 528 bytes: the frame argument's copy, then the frame. -/
theorem signCached_framed (hl : Proof.Ed448.BaseLadder2Ok) :
    Verified RISCV64.target signCachedCode (Spec.Ed448.signCachedContract RISCV64.abi (1168 + 528)) :=
  Verified.stackScratchArgs (sig := Spec.Ed448.signCachedSig) (nm := "frame") (e := .u64) (n := 65)
    (pre := Proof.Ed448.WholeLocal.signCachedPre RISCV64.abi.ptrBits)
    (post := Proof.Ed448.WholeLocal.signCachedPost RISCV64.abi.ptrBits) (wa := true) (stack := 1168) (bytes := 528)
    (m := 0) (signCached_verified hl) (by decide) (by decide) (Proof.Ed448.WholeLocal.signCachedPre_local _)
    (Proof.Ed448.WholeLocal.signCachedPost_local _)
    (fun vs m m₁ m₂ r hl _ => Proof.Ed448.WholeLocal.signCachedPostOut_local _ vs m m₁ m₂ r hl)
    signFrameSat_pre

end VG.Proof.Ed448.RISCV64.Whole

end

/-!
# Ed448 on RISC-V, as emitted

`vg_ed448_public_key`, `vg_ed448_sign_cached` and `vg_ed448_verify` with
their cleanup (`Impl.Ed448.RISCV64.Fn`): each meets its contract in constant
time and returns without secret residue (`VerifiedScrubbed`, by
`RISCV64.Scrub.verifiedScrubbedAll`), which is what its registration binds. What
the cleanup needs of each function's code (`Scrub.scrubSide`) is evaluated
here, by the kernel.
-/

@[expose] public section

namespace VG.Proof.Ed448.RISCV64.Fn

open VG.RISCV64 VG.RISCV64.Scrub VG.Proof.Ed448.RISCV64.Scrub

/-- What `framedScrubbedAll` needs of the code of each function below. -/
structure Sides : Prop where
  publicKey : scrubSide Impl.Ed448.RISCV64.Whole.publicKeyCode 1328 0 [] = true
  signCached : scrubSide Impl.Ed448.RISCV64.Whole.signCachedCode 1696 0 [] = true
  verify : scrubSide Impl.Ed448.RISCV64.Whole.verifyCode 1616 32 [] = true

/-- `Sides`: one kernel evaluation (`lit_decide_all`), which walks the code that the functions share once. -/
theorem sides : Sides := by lit_decide_all

theorem publicKey :
    VerifiedScrubbed target Impl.Ed448.RISCV64.Fn.publicKey (Spec.Ed448.publicKeyContract abi (1328 + 16)) 0 :=
  framedScrubbedAll (api := Spec.Ed448.publicKeyApi) (W := 1328)
    { code := Impl.Ed448.RISCV64.Whole.publicKeyCode,
      verified := Whole.publicKey_framed Proof.Ed448.baseLadder2_ok }
    (publicKeyOut _) sides.publicKey
    (hsat := by frame_sat)

theorem signCached :
    VerifiedScrubbed target Impl.Ed448.RISCV64.Fn.signCached (Spec.Ed448.signCachedContract abi (1696 + 16)) 0 :=
  framedScrubbedAll (api := Spec.Ed448.signCachedApi) (W := 1696)
    { code := Impl.Ed448.RISCV64.Whole.signCachedCode,
      verified := Whole.signCached_framed Proof.Ed448.baseLadder2_ok }
    (signCachedOut _) sides.signCached
    (hsat := by exact Whole.signFrameSat_pre16)

theorem verify :
    VerifiedScrubbed target Impl.Ed448.RISCV64.Fn.verify (Spec.Ed448.verifyContract abi (1616 + 16)) 32 :=
  framedScrubbedAll (api := Spec.Ed448.verifyApi) (W := 1616)
    { code := Impl.Ed448.RISCV64.Whole.verifyCode, verified := Whole.verify_framed Proof.Ed448.recover_ok }
    (verifyOut _) sides.verify
    (hsat := by frame_sat)

end VG.Proof.Ed448.RISCV64.Fn
