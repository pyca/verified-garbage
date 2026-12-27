module

public import VerifiedGarbage.Impl.Ed25519.X86_64.ScalarBasePrecomputed
public import VerifiedGarbage.Impl.Ed25519.X86_64.InvCall
public import VerifiedGarbage.Impl.Ed25519.X86_64.KeyPair
public import VerifiedGarbage.Impl.Ed25519.X86_64.SignCached
public import VerifiedGarbage.Proof.Ed25519.X86_64.KeyPair
public import VerifiedGarbage.Proof.Ed25519.X86_64.SignCached.Expanded
import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Ed25519.X86_64.Ifma.CombLit
import VerifiedGarbage.Proof.Ed25519.X86_64.CombLit
import VerifiedGarbage.Proof.X25519.X86_64.InvCallLit
import VerifiedGarbage.Proof.Ed25519.X86_64.VerifyCTLit
import VerifiedGarbage.Proof.Ed25519.X86_64.VerifyLit
public import VerifiedGarbage.Impl.Ed25519.X86_64.VerifyIfma
public import VerifiedGarbage.Impl.Ed25519.X86_64.VerifyMessage
public import VerifiedGarbage.Proof.Sha512.X86_64.Variant
public import VerifiedGarbage.Proof.Ed25519.X86_64.VerifyMessage.Verified
public import VerifiedGarbage.Spec.Ed25519.Contract
public import VerifiedGarbage.Spec.Ed25519.ExpandedSign
public import VerifiedGarbage.Spec.Ed25519.KeyPair
public import VerifiedGarbage.Proof.Framework.X86_64.Scrub
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubCall
public import VerifiedGarbage.Proof.Framework.X86_64.FramedScrub
import VerifiedGarbage.Proof.Framework.X86_64.SatOf
import VerifiedGarbage.Proof.Framework.X86_64.RecordedNamed
import VerifiedGarbage.Proof.Ed25519.Local
import VerifiedGarbage.Proof.Ed25519.WholeLocal

/-!
# Ed25519 on x86-64, without secret residue

The postconditions of `vg_ed25519_key_pair` and `vg_ed25519_sign_expanded`
read the memory on return only within their outputs, and that of
`vg_ed25519_verify` not at all (`X86_64.Scrub.PostOut`), whatever tables of
constants their code takes: each implementation returns with its whole stack
wiped (`Impl.Scrub.X86_64.scrubAll`).
-/

@[expose] public section

namespace VG.Proof.Ed25519.X86_64.Scrub

open VG.X86_64 VG.X86_64.Scrub
open VG.Proof.Ed25519.WholeLocal (bytesAt_congr)

variable (cs : List (String × List (BitVec 64))) (stack : Nat)

theorem keyPairOut :
    PostOut (Spec.Ed25519.keyPairContract (X86_64.abi.withConsts cs) stack) (Spec.Ed25519.keyPairSig.retBits 64) :=
  postOut_of_local (ScrubAbi.consts cs) fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [o, ex, sd, sc], _ =>
      simp only [Spec.Ed25519.keyPairSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Spec.Ed25519.bytesAt m₂ ex 64 = _ ∧ Spec.Ed25519.bytesAt m₂ o 32 = _
      rw [bytesAt_congr hb.2.1, bytesAt_congr hb.1]
      exact h

theorem signExpandedOut :
    PostOut (Spec.Ed25519.signExpandedContract (X86_64.abi.withConsts cs) stack)
      (Spec.Ed25519.signExpandedSig.retBits 64) :=
  postOut_of_local (ScrubAbi.consts cs) fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [o, ex, pk, msg, len, sc], _ =>
      simp only [Spec.Ed25519.signExpandedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
      show ∀ seed : List Byte, _ → _ → Spec.Ed25519.bytesAt m₂ o 64 = _
      rw [bytesAt_congr hb.1]
      exact h

theorem verifyOut :
    PostOut (Spec.Ed25519.verifyContract (X86_64.abi.withConsts cs) stack) (Spec.Ed25519.verifySig.retBits 64) :=
  postOut_of_local (ScrubAbi.consts cs) fun vs m m₁ m₂ r hlen _ h => by
    match vs, hlen with
    | [_, _, _, _, _], _ => exact h


/-! ## The functions as emitted

Each is generic over the SHA-512 compression function it calls (a variant,
`Proof.Sha512.X86_64.Compress`): its code with a stub in the compression
function's place (`stubC`, of the same scratch space), which the kernel
evaluates once for each scratch space a compression function may have
(`VerifyStub`, `SignStub`, `KeyPairStub`), and what the compression
function proves of its own code where it is defined (`Compress.side`) give
the cleanup's side conditions (`verifiedScrubbedAllFill`). The cleanup's
level is the compression function's joined with that of the function's own
instructions (`lv`). -/

/-- A stub of a SHA-512 compression function, with the scratch space `so`. -/
def stubC (so : Nat) : Impl.Sha512.X86_64.Stream.Callee := ⟨"vg_sha512_compress", .block [], so⟩

theorem updateOwn_fill {k : Nat} {so : Nat} {nm : String} {cd : Prog isa}
    (hd : calleeSide cd k 0 = true) :
    Fill k (fun _ => 0) (Impl.Sha512.X86_64.Stream.updateOwn (stubC so))
      (Impl.Sha512.X86_64.Stream.updateOwn ⟨nm, cd, so⟩) := by
  unfold Impl.Sha512.X86_64.Stream.updateOwn Impl.MdStream.X86_64.update
  fill_calls

theorem finalizeOwn_fill {k : Nat} {so : Nat} {nm : String} {cd : Prog isa}
    (hd : calleeSide cd k 0 = true) :
    Fill k (fun _ => 0) (Impl.Sha512.X86_64.Stream.finalizeOwn (stubC so))
      (Impl.Sha512.X86_64.Stream.finalizeOwn ⟨nm, cd, so⟩) := by
  unfold Impl.Sha512.X86_64.Stream.finalizeOwn Impl.MdStream.X86_64.finalize
  fill_calls

section
variable {fld : Impl.Ed25519.X86_64.Arith} {win : Prog isa} {fs : String}

theorem verify_fill {k so : Nat} {nm sfx : String} {cd : Prog isa} (hd : calleeSide cd k 0 = true) :
    Fill k (fun _ => 0) (Impl.Ed25519.X86_64.VerifyMessage.code fld win fs (stubC so) "")
      (Impl.Ed25519.X86_64.VerifyMessage.code fld win fs ⟨nm, cd, so⟩ sfx) := by
  refine Fill.frame _ _ (Fill.seq ?_ (Fill.refl _))
  unfold Impl.Ed25519.X86_64.VerifyMessage.hash Impl.Ed25519.X86_64.callWith
  exact .seq (Fill.refl _) (.seq (.seq (Fill.refl _) (.call _ _ (updateOwn_fill hd)))
    (.seq (.seq (Fill.refl _) (.call _ _ (updateOwn_fill hd)))
    (.seq (.seq (Fill.refl _) (.call _ _ (updateOwn_fill hd)))
      (.seq (Fill.refl _) (.call _ _ (finalizeOwn_fill hd))))))

/-- What the cleanup of `vg_ed25519_verify` with the field arithmetic `fld`
and the windows `win` needs of its code with a stub for each scratch space a
compression function may have, at the level `lv` of its own instructions. -/
def VerifyStub (lv : Impl.Scrub.X86_64.VecLevel) (fld : Impl.Ed25519.X86_64.Arith) (win : Prog isa)
    (fs : String) : Prop :=
  ∀ so, so = 0 ∨ so = 192 ∨ so = 1328 →
    stubSide (Impl.Ed25519.X86_64.VerifyMessage.code fld win fs (stubC so) "") lv.level (fun _ => 0) 184 [] = true

/-- `vg_ed25519_verify` with the SHA-512 compression function `c`, as emitted
(`Impl.Ed25519.X86_64.VerifyMessage.Fn.verify`), its cleanup included, meets
its contract in constant time and returns without secret residue. -/
theorem verify_scrubbed.body [Proof.Ed25519.X86_64.EdArith fld] (c : Proof.Sha512.X86_64.Compress)
    (hq : Proof.Ed25519.X86_64.VerifyMessage.EqCode fld win) (lv : Impl.Scrub.X86_64.VecLevel)
    (hs : VerifyStub lv fld win fs) :
    VerifiedScrubbed X86_64.target
      (Impl.Ed25519.X86_64.VerifyMessage.Fn.verify.body (c.level.join lv) fld win fs c.callee c.suffix)
      (Spec.Ed25519.verifyApi.contract (X86_64.abi.withConsts Impl.Ed25519.X86_64.baseOddConsts) 184) 32 := by
  have hv := Proof.Ed25519.X86_64.VerifyMessage.verified (fs := fs) hq c
  have hsp := Proof.Ed25519.X86_64.VerifyMessage.spSafe (fs := fs) hq c
  have hd := calleeSide_mono (level_join_left c.level lv) (Nat.le_refl 0) c.side
  have hso := c.hso
  generalize c.callee = f at hv hsp hd hso ⊢
  obtain ⟨nm, cd, so⟩ := f
  exact verifiedScrubbedAllFill (api := Spec.Ed25519.verifyApi)
    (a := Impl.Ed25519.X86_64.VerifyMessage.code fld win fs (stubC so) "") (ks := lv.level) (n := fun _ => 0)
    { code := Impl.Ed25519.X86_64.VerifyMessage.code fld win fs ⟨nm, cd, so⟩ c.suffix
      stack := 184
      verified := hv
      spSafe := hsp } (c.level.join lv) (verifyOut Impl.Ed25519.X86_64.baseOddConsts 184)
    (verify_fill hd) (level_join_right _ _) (Nat.le_refl _) (ha := hs so hso)

/-- `verify_scrubbed.body` in a frame with a record, the functions X25519 calls too saving theirs. -/
theorem verify_scrubbed [Proof.Ed25519.X86_64.EdArith fld] (c : Proof.Sha512.X86_64.Compress)
    (hq : Proof.Ed25519.X86_64.VerifyMessage.EqCode fld win) (lv : Impl.Scrub.X86_64.VecLevel)
    (hs : VerifyStub lv fld win fs) :
    VerifiedScrubbed X86_64.target
      (Impl.Ed25519.X86_64.VerifyMessage.Fn.verify (c.level.join lv) fld win fs c.callee c.suffix)
      (Spec.Ed25519.verifyApi.contract (X86_64.abi.withConsts Impl.Ed25519.X86_64.baseOddConsts) (184 + 8 * 1 + 16)) 32 := by
  have hv := Proof.Ed25519.X86_64.VerifyMessage.verified (fs := fs) hq c
  have hsp := Proof.Ed25519.X86_64.VerifyMessage.spSafe (fs := fs) hq c
  have hd := calleeSide_mono (level_join_left c.level lv) (Nat.le_refl 0) c.side
  have hso := c.hso
  generalize c.callee = f at hv hsp hd hso ⊢
  obtain ⟨nm, cd, so⟩ := f
  have hf := fill_factsFp (ks := lv.level) (n := fun _ => 0) (stack := 184)
    (a := Impl.Ed25519.X86_64.VerifyMessage.code fld win fs (stubC so) "") (b := Impl.Ed25519.X86_64.VerifyMessage.code fld win fs ⟨nm, cd, so⟩ c.suffix)
    (verify_fill hd) (level_join_right c.level lv) (hs so hso)
  exact recordedNamed (sig := Spec.Ed25519.verifySig)
    (K := fun n => Spec.Ed25519.verifyContract (X86_64.abi.withConsts Impl.Ed25519.X86_64.baseOddConsts) n) (stack := 184)
    (d := 1) (c := Impl.Ed25519.X86_64.VerifyMessage.code fld win fs ⟨nm, cd, so⟩ c.suffix) (n := 184)
    (RecAbi.abi.withConsts _) (FrameAbi.consts _) (Proof.Ed25519.verify_local _)
    (verifiedScrubbedAllFill (api := Spec.Ed25519.verifyApi)
    (a := Impl.Ed25519.X86_64.VerifyMessage.code fld win fs (stubC so) "") (ks := lv.level) (n := fun _ => 0)
    { code := Impl.Ed25519.X86_64.VerifyMessage.code fld win fs ⟨nm, cd, so⟩ c.suffix
      stack := 184
      verified := hv
      spSafe := hsp } (c.level.join lv) (verifyOut Impl.Ed25519.X86_64.baseOddConsts 184)
    (verify_fill hd) (level_join_right _ _) (Nat.le_refl _) (ha := hs so hso))
    hsp hf.2.2 hf.1 (Nat.le_refl _) hf.2.1
    (VG.X86_64.sat_constsOf [] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem verify_spSafe (c : Proof.Sha512.X86_64.Compress) (hq : Proof.Ed25519.X86_64.VerifyMessage.EqCode fld win)
    (lv : Impl.Scrub.X86_64.VecLevel) :
    (Impl.Ed25519.X86_64.VerifyMessage.Fn.verify lv fld win fs c.callee c.suffix).all
      (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.Ed25519.X86_64.VerifyMessage.Fn.verify
  unfold Impl.Ed25519.X86_64.VerifyMessage.Fn.verify.body
  exact recordedNamed_spSafe (scrubKs_spSafe (Proof.Ed25519.X86_64.VerifyMessage.spSafe (fs := fs) hq c))

end

/-- What holds of each scratch space a compression function may have: one
check, in which the kernel evaluates once the code they share. -/
theorem stubs3 {P : Nat → Bool} (h : (P 0 && P 192 && P 1328) = true) :
    ∀ so, so = 0 ∨ so = 192 ∨ so = 1328 → P so = true := by
  simp only [Bool.and_eq_true] at h
  rintro so (rfl | rfl | rfl)
  · exact h.1.1
  · exact h.1.2
  · exact h.2

/-- `stubs3`, of two properties at once. -/
theorem stubs6 {P Q : Nat → Bool} (h : ((P 0 && P 192 && P 1328) && (Q 0 && Q 192 && Q 1328)) = true) :
    (∀ so, so = 0 ∨ so = 192 ∨ so = 1328 → P so = true) ∧ ∀ so, so = 0 ∨ so = 192 ∨ so = 1328 → Q so = true := by
  rw [Bool.and_eq_true] at h
  exact ⟨stubs3 h.1, stubs3 h.2⟩

theorem verify_stub_ifma :
    VerifyStub .avx Impl.X25519.X86_64.adx Impl.Ed25519.X86_64.Ifma.windows "_ifma" :=
  stubs3 (by lit_decide)


theorem verify_stub_adx :
    VerifyStub .sse Impl.X25519.X86_64.adx (Impl.Ed25519.X86_64.windows Impl.X25519.X86_64.adx) "_adx" :=
  stubs3 (by lit_decide)

theorem verify_stub_baseline :
    VerifyStub .sse Impl.X25519.X86_64.baseline (Impl.Ed25519.X86_64.windows Impl.X25519.X86_64.baseline) "" :=
  stubs3 (by lit_decide)

section
variable {bs : Prog isa} {fs : String}

theorem update_fill {k so : Nat} {nm sfx : String} {cd : Prog isa} (hd : calleeSide cd k 0 = true)
    (args : List Instr) :
    Fill k (fun _ => 0) (Impl.Ed25519.X86_64.SignCached.update (stubC so) "" args)
      (Impl.Ed25519.X86_64.SignCached.update ⟨nm, cd, so⟩ sfx args) :=
  .seq (Fill.refl _) (.call _ _ (updateOwn_fill hd))

theorem finalize_fill {k so : Nat} {nm sfx : String} {cd : Prog isa} (hd : calleeSide cd k 0 = true)
    (n : Nat) (w : Bool) :
    Fill k (fun _ => 0) (Impl.Ed25519.X86_64.SignCached.finalize (stubC so) "" n w)
      (Impl.Ed25519.X86_64.SignCached.finalize ⟨nm, cd, so⟩ sfx n w) :=
  .seq (Fill.refl _) (.call _ _ (finalizeOwn_fill hd))

theorem sign_fill {k so : Nat} {nm sfx : String} {cd : Prog isa} (hd : calleeSide cd k 0 = true) :
    Fill k (fun _ => 0) (Impl.Ed25519.X86_64.SignCached.codeExpanded bs fs (stubC so) "")
      (Impl.Ed25519.X86_64.SignCached.codeExpanded bs fs ⟨nm, cd, so⟩ sfx) :=
  .frame _ _ (.seq (Fill.refl _) (.seq (Fill.refl _)
    (.seq (.seq (Fill.refl _) (.seq (update_fill hd _) (.seq (update_fill hd _) (finalize_fill hd _ _))))
    (.seq (Fill.refl _) (.seq (Fill.refl _)
    (.seq (.seq (Fill.refl _) (.seq (update_fill hd _) (.seq (update_fill hd _)
      (.seq (update_fill hd _) (finalize_fill hd _ _)))))
    (Fill.refl _)))))))

/-- What the cleanup of `vg_ed25519_sign_expanded` with the base-point
multiplication `bs` needs of its code with a stub for each scratch space a
compression function may have, at the level `lv` of its own instructions. -/
def SignStub (lv : Impl.Scrub.X86_64.VecLevel) (bs : Prog isa) (fs : String) : Prop :=
  ∀ so, so = 0 ∨ so = 192 ∨ so = 1328 →
    stubSide (Impl.Ed25519.X86_64.SignCached.codeExpanded bs fs (stubC so) "") lv.level (fun _ => 0) 272 [] = true

/-- `vg_ed25519_sign_expanded` with the SHA-512 compression function `c`, as
emitted (`Impl.Ed25519.X86_64.SignCached.Fn.signExpanded`), its cleanup
included, meets its contract in constant time and returns without secret
residue. -/
theorem signExpanded_scrubbed.body [Proof.Ed25519.X86_64.EdBase bs] (c : Proof.Sha512.X86_64.Compress)
    (lv : Impl.Scrub.X86_64.VecLevel) (hs : SignStub lv bs fs) :
    VerifiedScrubbed X86_64.target
      (Impl.Ed25519.X86_64.SignCached.Fn.signExpanded.body (c.level.join lv) bs fs c.callee c.suffix)
      (Spec.Ed25519.signExpandedApi.contract (X86_64.abi.withConsts Impl.Ed25519.X86_64.combConsts) 272) 0 := by
  have hv := Proof.Ed25519.X86_64.SignCached.verifiedE (bs := bs) (fs := fs) c
  have hsp := Proof.Ed25519.X86_64.SignCached.spSafeE (bs := bs) (fs := fs) c
  have hd := calleeSide_mono (level_join_left c.level lv) (Nat.le_refl 0) c.side
  have hso := c.hso
  generalize c.callee = f at hv hsp hd hso ⊢
  obtain ⟨nm, cd, so⟩ := f
  exact verifiedScrubbedAllFill (api := Spec.Ed25519.signExpandedApi)
    (a := Impl.Ed25519.X86_64.SignCached.codeExpanded bs fs (stubC so) "") (ks := lv.level) (n := fun _ => 0)
    { code := Impl.Ed25519.X86_64.SignCached.codeExpanded bs fs ⟨nm, cd, so⟩ c.suffix
      stack := 272
      verified := hv
      spSafe := hsp } (c.level.join lv) (signExpandedOut Impl.Ed25519.X86_64.combConsts 272)
    (sign_fill hd) (level_join_right _ _) (Nat.le_refl _) (ha := hs so hso)

/-- A state that `vg_ed25519_sign_expanded`'s contract admits with the frame
records' 32 more bytes of stack: the witness of its proof
(`SignCached.satStateTE`). -/
theorem signExpanded_sat32 :
    ∃ s, (Spec.Ed25519.signExpandedContract (X86_64.abi.withConsts Impl.Ed25519.X86_64.combConsts) (272 + 32)).pre s := by
  open Proof.Ed25519.X86_64.SignCached in
  obtain ⟨-, hrd, hw, o1, o2, o3, o4, -, r1, n1, c1, c2, c3, -, -, -, r2, r3, r4, -, r5, n3, n4, n2, n5, pk, held, fit,
    hdw⟩ := sat_localE
  have hrsp : 272 + 32 ≤ (satStateTE.gpr .rsp).toNat := by decide
  have hal : (satStateTE.syms Impl.Ed25519.X86_64.combSym).toNat % 64 = 0 := by decide
  have k1 : Region.Disjoint ⟨satStateTE.gpr .rsp - BitVec.ofNat 64 (272 + 32), 272 + 32⟩ ⟨satStateTE.gpr .rdi, 64⟩ :=
    Region.disjoint_of_sep (by decide)
  have k2 : Region.Disjoint ⟨satStateTE.gpr .rsp - BitVec.ofNat 64 (272 + 32), 272 + 32⟩ ⟨satStateTE.gpr .rsi, 64⟩ :=
    Region.disjoint_of_sep (by decide)
  have k3 : Region.Disjoint ⟨satStateTE.gpr .rsp - BitVec.ofNat 64 (272 + 32), 272 + 32⟩ ⟨satStateTE.gpr .rdx, 32⟩ :=
    Region.disjoint_of_sep (by decide)
  have k4 : Region.Disjoint ⟨satStateTE.gpr .rsp - BitVec.ofNat 64 (272 + 32), 272 + 32⟩
      ⟨satStateTE.gpr .rcx, (satStateTE.gpr .r8).toNat⟩ := Region.disjoint_of_sep (by decide)
  have k5 : Region.Disjoint ⟨satStateTE.gpr .rsp - BitVec.ofNat 64 (272 + 32), 272 + 32⟩ ⟨satStateTE.gpr .r9, 8192⟩ :=
    Region.disjoint_of_sep (by decide)
  have hcs : Region.Disjoint (combRegion (satStateTE.syms Impl.Ed25519.X86_64.combSym))
      ⟨satStateTE.gpr .rsp - BitVec.ofNat 64 (272 + 32), 272 + 32⟩ := Region.disjoint_of_sep (by decide)
  refine ⟨satStateTE, ?_⟩
  generalize satStateTE = s at *
  sig_pre [Spec.Ed25519.signExpandedContract, Spec.Ed25519.signExpandedSig,
    Spec.Ed25519.scratchWords, X86_64.abi, X86_64.argRegs, Proof.Ed25519.X86_64.combConsts_eq,
    Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow, Proof.Ed25519.X86_64.combWords_length]
  sig_and_intros
  all_goals first
    | with_reducible assumption
    | (rw [hrd]; rfl)
    | (rw [hw]; exact fun r hr => hdw r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with h | h <;> simp [h]))
    | exact hdw _ (by simp)

/-- `signExpanded_scrubbed.body` in a frame with a record, the functions X25519 calls too saving theirs. -/
theorem signExpanded_scrubbed [Proof.Ed25519.X86_64.EdBase bs] (c : Proof.Sha512.X86_64.Compress)
    (lv : Impl.Scrub.X86_64.VecLevel) (hs : SignStub lv bs fs) :
    VerifiedScrubbed X86_64.target
      (Impl.Ed25519.X86_64.SignCached.Fn.signExpanded (c.level.join lv) bs fs c.callee c.suffix)
      (Spec.Ed25519.signExpandedApi.contract (X86_64.abi.withConsts Impl.Ed25519.X86_64.combConsts) (272 + 8 * 2 + 16)) 0 := by
  have hv := Proof.Ed25519.X86_64.SignCached.verifiedE (bs := bs) (fs := fs) c
  have hsp := Proof.Ed25519.X86_64.SignCached.spSafeE (bs := bs) (fs := fs) c
  have hd := calleeSide_mono (level_join_left c.level lv) (Nat.le_refl 0) c.side
  have hso := c.hso
  generalize c.callee = f at hv hsp hd hso ⊢
  obtain ⟨nm, cd, so⟩ := f
  have hf := fill_factsFp (ks := lv.level) (n := fun _ => 0) (stack := 272)
    (a := Impl.Ed25519.X86_64.SignCached.codeExpanded bs fs (stubC so) "") (b := Impl.Ed25519.X86_64.SignCached.codeExpanded bs fs ⟨nm, cd, so⟩ c.suffix)
    (sign_fill hd) (level_join_right c.level lv) (hs so hso)
  exact recordedNamed (sig := Spec.Ed25519.signExpandedSig)
    (K := fun n => Spec.Ed25519.signExpandedContract (X86_64.abi.withConsts Impl.Ed25519.X86_64.combConsts) n) (stack := 272)
    (d := 2) (c := Impl.Ed25519.X86_64.SignCached.codeExpanded bs fs ⟨nm, cd, so⟩ c.suffix) (n := 272)
    (RecAbi.abi.withConsts _) (FrameAbi.consts _) (Proof.Ed25519.signExpanded_local _)
    (verifiedScrubbedAllFill (api := Spec.Ed25519.signExpandedApi)
    (a := Impl.Ed25519.X86_64.SignCached.codeExpanded bs fs (stubC so) "") (ks := lv.level) (n := fun _ => 0)
    { code := Impl.Ed25519.X86_64.SignCached.codeExpanded bs fs ⟨nm, cd, so⟩ c.suffix
      stack := 272
      verified := hv
      spSafe := hsp } (c.level.join lv) (signExpandedOut Impl.Ed25519.X86_64.combConsts 272)
    (sign_fill hd) (level_join_right _ _) (Nat.le_refl _) (ha := hs so hso))
    hsp hf.2.2 hf.1 (Nat.le_refl _) hf.2.1 signExpanded_sat32

theorem signExpanded_spSafe [Proof.Ed25519.X86_64.EdBase bs] (c : Proof.Sha512.X86_64.Compress)
    (lv : Impl.Scrub.X86_64.VecLevel) :
    (Impl.Ed25519.X86_64.SignCached.Fn.signExpanded lv bs fs c.callee c.suffix).all
      (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.Ed25519.X86_64.SignCached.Fn.signExpanded
  unfold Impl.Ed25519.X86_64.SignCached.Fn.signExpanded.body
  exact recordedNamed_spSafe (scrubKs_spSafe (Proof.Ed25519.X86_64.SignCached.spSafeE (bs := bs) (fs := fs) c))

theorem dg_fill {k so : Nat} {nm : String} {cd : Prog isa} (hd : calleeSide cd k 0 = true) :
    Fill k (fun _ => 0) (Proof.Sha512.X86_64.OneShot.digest (Impl.MdStream.X86_64.out64 8) Spec.Sha512.H0_512 (stubC so))
      (Proof.Sha512.X86_64.OneShot.digest (Impl.MdStream.X86_64.out64 8) Spec.Sha512.H0_512 ⟨nm, cd, so⟩) := by
  fill_calls

/-- `vg_ed25519_key_pair`'s code with the digest of a stub compression
function of the scratch space `so`. -/
abbrev keyPairStub (bs : Prog isa) (fs : String) (so : Nat) : Prog isa :=
  Impl.Ed25519.X86_64.KeyPair.keyPair "vg_sha512_digest_core"
    (Proof.Sha512.X86_64.OneShot.digest (Impl.MdStream.X86_64.out64 8) Spec.Sha512.H0_512 (stubC so))
    ("vg_ed25519_public_key_expanded" ++ fs) (Impl.Ed25519.X86_64.publicKeyExpanded bs fs)

/-- What the cleanup of `vg_ed25519_key_pair` with the base-point
multiplication `bs` needs of its code with a stub for each scratch space a
compression function may have, at the level `lv` of its own instructions. -/
def KeyPairStub (lv : Impl.Scrub.X86_64.VecLevel) (bs : Prog isa) (fs : String) : Prop :=
  ∀ so, so = 0 ∨ so = 192 ∨ so = 1328 → stubSide (keyPairStub bs fs so) lv.level (fun _ => 0) 1632 [] = true

/-- `vg_ed25519_key_pair` with the SHA-512 compression function `c`, as
emitted (`Impl.Ed25519.X86_64.KeyPair.Fn.keyPair`), its cleanup included,
meets its contract in constant time and returns without secret residue. -/
theorem keyPair_scrubbed.body [Proof.Ed25519.X86_64.EdBase bs] (c : Proof.Sha512.X86_64.Compress)
    (lv : Impl.Scrub.X86_64.VecLevel) (hs : KeyPairStub lv bs fs) :
    VerifiedScrubbed X86_64.target
      (Impl.Ed25519.X86_64.KeyPair.Fn.keyPair.body (c.level.join lv)
        (Spec.Sha512.digest512Api.name ++ c.suffix ++ "_core") (Proof.Ed25519.X86_64.KeyPair.dgCode c)
        ("vg_ed25519_public_key_expanded" ++ fs) (Impl.Ed25519.X86_64.publicKeyExpanded bs fs))
      (Spec.Ed25519.keyPairApi.contract (X86_64.abi.withConsts Impl.Ed25519.X86_64.combConsts) 1632) 0 := by
  have hv := Proof.Ed25519.X86_64.KeyPair.verified c bs fs
    (dn := Spec.Sha512.digest512Api.name ++ c.suffix ++ "_core") (pn := "vg_ed25519_public_key_expanded" ++ fs)
  have hsp := Proof.Ed25519.X86_64.KeyPair.spSafe c bs fs
    (dn := Spec.Sha512.digest512Api.name ++ c.suffix ++ "_core") (pn := "vg_ed25519_public_key_expanded" ++ fs)
  have hd := calleeSide_mono (level_join_left c.level lv) (Nat.le_refl 0) c.side
  have hso := c.hso
  generalize Spec.Sha512.digest512Api.name ++ c.suffix ++ "_core" = dn at hv hsp ⊢
  unfold Proof.Ed25519.X86_64.KeyPair.dgCode at hv hsp ⊢
  generalize c.callee = f at hv hsp hd hso ⊢
  obtain ⟨nm, cd, so⟩ := f
  exact verifiedScrubbedAllFill (api := Spec.Ed25519.keyPairApi) (a := keyPairStub bs fs so) (ks := lv.level)
    (n := fun _ => 0)
    { code := Impl.Ed25519.X86_64.KeyPair.keyPair dn
        (Proof.Sha512.X86_64.OneShot.digest (Impl.MdStream.X86_64.out64 8) Spec.Sha512.H0_512 ⟨nm, cd, so⟩)
        ("vg_ed25519_public_key_expanded" ++ fs) (Impl.Ed25519.X86_64.publicKeyExpanded bs fs)
      stack := 1632
      verified := hv
      spSafe := hsp } (c.level.join lv) (keyPairOut Impl.Ed25519.X86_64.combConsts 1632)
    (.frame _ _ (.seq (Fill.refl _) (.seq (.call _ _ (dg_fill hd)) (Fill.refl _))))
    (level_join_right _ _) (Nat.le_refl _) (ha := hs so hso)

/-- `keyPair_scrubbed.body` in a frame with a record, the functions X25519 calls too saving theirs. -/
theorem keyPair_scrubbed [Proof.Ed25519.X86_64.EdBase bs] (c : Proof.Sha512.X86_64.Compress)
    (lv : Impl.Scrub.X86_64.VecLevel) (hs : KeyPairStub lv bs fs) :
    VerifiedScrubbed X86_64.target
      (Impl.Ed25519.X86_64.KeyPair.Fn.keyPair (c.level.join lv)
        (Spec.Sha512.digest512Api.name ++ c.suffix ++ "_core") (Proof.Ed25519.X86_64.KeyPair.dgCode c)
        ("vg_ed25519_public_key_expanded" ++ fs) (Impl.Ed25519.X86_64.publicKeyExpanded bs fs))
      (Spec.Ed25519.keyPairApi.contract (X86_64.abi.withConsts Impl.Ed25519.X86_64.combConsts) (1632 + 8 * 2 + 16)) 0 := by
  have hv := Proof.Ed25519.X86_64.KeyPair.verified c bs fs
    (dn := Spec.Sha512.digest512Api.name ++ c.suffix ++ "_core") (pn := "vg_ed25519_public_key_expanded" ++ fs)
  have hsp := Proof.Ed25519.X86_64.KeyPair.spSafe c bs fs
    (dn := Spec.Sha512.digest512Api.name ++ c.suffix ++ "_core") (pn := "vg_ed25519_public_key_expanded" ++ fs)
  have hd := calleeSide_mono (level_join_left c.level lv) (Nat.le_refl 0) c.side
  have hso := c.hso
  generalize Spec.Sha512.digest512Api.name ++ c.suffix ++ "_core" = dn at hv hsp ⊢
  unfold Proof.Ed25519.X86_64.KeyPair.dgCode at hv hsp ⊢
  generalize c.callee = f at hv hsp hd hso ⊢
  obtain ⟨nm, cd, so⟩ := f
  have hf := fill_factsFp (ks := lv.level) (n := fun _ => 0) (stack := 1632)
    (a := keyPairStub bs fs so) (b := Impl.Ed25519.X86_64.KeyPair.keyPair dn
        (Proof.Sha512.X86_64.OneShot.digest (Impl.MdStream.X86_64.out64 8) Spec.Sha512.H0_512 ⟨nm, cd, so⟩)
        ("vg_ed25519_public_key_expanded" ++ fs) (Impl.Ed25519.X86_64.publicKeyExpanded bs fs))
    (.frame _ _ (.seq (Fill.refl _) (.seq (.call _ _ (dg_fill hd)) (Fill.refl _)))) (level_join_right c.level lv) (hs so hso)
  exact recordedNamed (sig := Spec.Ed25519.keyPairSig)
    (K := fun n => Spec.Ed25519.keyPairContract (X86_64.abi.withConsts Impl.Ed25519.X86_64.combConsts) n) (stack := 1632)
    (d := 2) (c := Impl.Ed25519.X86_64.KeyPair.keyPair dn
        (Proof.Sha512.X86_64.OneShot.digest (Impl.MdStream.X86_64.out64 8) Spec.Sha512.H0_512 ⟨nm, cd, so⟩)
        ("vg_ed25519_public_key_expanded" ++ fs) (Impl.Ed25519.X86_64.publicKeyExpanded bs fs)) (n := 1632)
    (RecAbi.abi.withConsts _) (FrameAbi.consts _) (Proof.Ed25519.keyPair_local _)
    (verifiedScrubbedAllFill (api := Spec.Ed25519.keyPairApi) (a := keyPairStub bs fs so) (ks := lv.level)
    (n := fun _ => 0)
    { code := Impl.Ed25519.X86_64.KeyPair.keyPair dn
        (Proof.Sha512.X86_64.OneShot.digest (Impl.MdStream.X86_64.out64 8) Spec.Sha512.H0_512 ⟨nm, cd, so⟩)
        ("vg_ed25519_public_key_expanded" ++ fs) (Impl.Ed25519.X86_64.publicKeyExpanded bs fs)
      stack := 1632
      verified := hv
      spSafe := hsp } (c.level.join lv) (keyPairOut Impl.Ed25519.X86_64.combConsts 1632)
    (.frame _ _ (.seq (Fill.refl _) (.seq (.call _ _ (dg_fill hd)) (Fill.refl _))))
    (level_join_right _ _) (Nat.le_refl _) (ha := hs so hso))
    hsp hf.2.2 hf.1 (Nat.le_refl _) hf.2.1
    (VG.X86_64.sat_constsOf [] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem keyPair_spSafe [Proof.Ed25519.X86_64.EdBase bs] (c : Proof.Sha512.X86_64.Compress)
    (lv : Impl.Scrub.X86_64.VecLevel) :
    (Impl.Ed25519.X86_64.KeyPair.Fn.keyPair lv (Spec.Sha512.digest512Api.name ++ c.suffix ++ "_core")
        (Proof.Ed25519.X86_64.KeyPair.dgCode c) ("vg_ed25519_public_key_expanded" ++ fs)
        (Impl.Ed25519.X86_64.publicKeyExpanded bs fs)).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.Ed25519.X86_64.KeyPair.Fn.keyPair
  unfold Impl.Ed25519.X86_64.KeyPair.Fn.keyPair.body
  exact recordedNamed_spSafe (scrubKs_spSafe (Proof.Ed25519.X86_64.KeyPair.spSafe c bs fs))

end

theorem base_stubs_ifma : SignStub .avx Impl.Ed25519.X86_64.scalarBase_ifmaC "_ifma" ∧
    KeyPairStub .avx Impl.Ed25519.X86_64.scalarBase_ifmaC "_ifma" :=
  stubs6 (by lit_decide)

theorem sign_stub_ifma : SignStub .avx Impl.Ed25519.X86_64.scalarBase_ifmaC "_ifma" := base_stubs_ifma.1

theorem keyPair_stub_ifma : KeyPairStub .avx Impl.Ed25519.X86_64.scalarBase_ifmaC "_ifma" := base_stubs_ifma.2

theorem base_stubs_adx : SignStub .avx Impl.Ed25519.X86_64.scalarBase_adxC "_adx" ∧
    KeyPairStub .avx Impl.Ed25519.X86_64.scalarBase_adxC "_adx" :=
  stubs6 (by lit_decide)

theorem sign_stub_adx : SignStub .avx Impl.Ed25519.X86_64.scalarBase_adxC "_adx" := base_stubs_adx.1

theorem keyPair_stub_adx : KeyPairStub .avx Impl.Ed25519.X86_64.scalarBase_adxC "_adx" := base_stubs_adx.2

theorem base_stubs_baseline : SignStub .sse (Impl.Ed25519.X86_64.scalarBase_precomputedC Impl.X25519.X86_64.baseline) "" ∧
    KeyPairStub .sse (Impl.Ed25519.X86_64.scalarBase_precomputedC Impl.X25519.X86_64.baseline) "" :=
  stubs6 (by lit_decide)

theorem sign_stub_baseline : SignStub .sse (Impl.Ed25519.X86_64.scalarBase_precomputedC Impl.X25519.X86_64.baseline) "" := base_stubs_baseline.1

theorem keyPair_stub_baseline : KeyPairStub .sse (Impl.Ed25519.X86_64.scalarBase_precomputedC Impl.X25519.X86_64.baseline) "" := base_stubs_baseline.2

end VG.Proof.Ed25519.X86_64.Scrub
