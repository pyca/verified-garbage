module

public import VerifiedGarbage.Impl.MlKem.X86_64.Fn
public import VerifiedGarbage.Proof.MlKem.X86_64.CallWipe
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubCall
import VerifiedGarbage.Proof.Framework.X86_64.GoFramed
import VerifiedGarbage.Proof.Framework.Lit

/-!
# ML-KEM's functions on x86-64, without secret residue

Each function as emitted (`Impl.MlKem.X86_64.Fn`), over any implementation of
`vg_mlkem_sample_ntt4` (`Sample4Impl`) and of `vg_zeroize` (`ZeroizeImpl`),
its whole stack wiped by its cleanup at the higher of their levels. Its code
is `callWipe` of the function's body, which inlines the implementation's
code, and of the zeroize function: the kernel evaluates what the cleanup
needs of `callWipe` with stubs of both once for each register and number of
bytes it wipes (`stub_*`), each implementation of `vg_mlkem_sample_ntt4`
what it needs of the bodies over it (`Sample4Impl.sides`), and each of
`vg_zeroize` what it needs of its code (`ZeroizeImpl.side`), where they are
defined.
-/

-- separate module: the kernel's evaluation of the cleanup's side conditions, which a registration file may not hold

@[expose] public section

namespace VG.Proof.MlKem.X86_64.KemScrub

open VG.X86_64 VG.X86_64.Scrub VG.Impl.Scrub.X86_64 VG.Impl.CallWipe.X86_64
open VG.Proof.Zeroize.X86_64 (ZeroizeImpl)

/-- The stack the body and the zeroize function need. -/
def stubStack : String → Nat := fun s => if s = "b" then 32 else 0

/-- `callWipe` over stubs of the body and the zeroize function. -/
def stub (r : Reg) (n : Nat) : Prog isa := callWipe r n "b" (.block []) "z" (.block [])

theorem callWipe_fill {k : Nat} (r : Reg) (n : Nat) (name zname : String) {body zcode : Prog isa}
    (hb : calleeSide body k 32 = true) (hz : calleeSide zcode k 0 = true) :
    Fill k stubStack (stub r n) (callWipe r n name body zname zcode) := by
  unfold stub callWipe; fill_calls

theorem callWipe_fillE {k : Nat} (r : Reg) {n m : Nat} (e : n = m) (name zname : String) {body zcode : Prog isa}
    (hb : calleeSide body k 32 = true) (hz : calleeSide zcode k 0 = true) :
    Fill k stubStack (stub r m) (callWipe r n name body zname zcode) := by
  subst e; exact callWipe_fill r n name zname hb hz

theorem stub_rcx : stubSide (stub .rcx 32768) VecLevel.sse.level stubStack 56 [] = true := by lit_decide
theorem stub_rcxj : stubSide (stub .rcx 21504) VecLevel.sse.level stubStack 56 [] = true := by lit_decide
theorem stub_rcxk : stubSide (stub .rcx 24576) VecLevel.sse.level stubStack 56 [] = true := by lit_decide
theorem stub_r9 : stubSide (stub .r9 32768) VecLevel.sse.level stubStack 56 [] = true := by lit_decide
theorem stub_r8 : stubSide (stub .r8 32768) VecLevel.sse.level stubStack 56 [] = true := by lit_decide
theorem stub_rcxz : stubSide (stub .rcx 20544) VecLevel.sse.level stubStack 56 [] = true := by lit_decide
theorem stub_r8z : stubSide (stub .r8 20544) VecLevel.sse.level stubStack 56 [] = true := by lit_decide
theorem stub_rcx16z : stubSide (stub .rcx 25632) VecLevel.sse.level stubStack 56 [] = true := by lit_decide
theorem stub_rcx16 : stubSide (stub .rcx 32704) VecLevel.sse.level stubStack 56 [] = true := by lit_decide
theorem stub_r916 : stubSide (stub .r9 32704) VecLevel.sse.level stubStack 56 [] = true := by lit_decide
theorem stub_r816 : stubSide (stub .r8 32704) VecLevel.sse.level stubStack 56 [] = true := by lit_decide
theorem stub_rcx32 : stubSide (stub .rcx 49152) VecLevel.sse.level stubStack 56 [] = true := by lit_decide
theorem stub_r932 : stubSide (stub .r9 49152) VecLevel.sse.level stubStack 56 [] = true := by lit_decide
theorem stub_r832 : stubSide (stub .r8 49152) VecLevel.sse.level stubStack 56 [] = true := by lit_decide

theorem wiped1024_cases (c : Impl.MlKem.X86_64.Callee4) :
    Impl.MlKem.X86_64.wiped1024 c = 32704 ∨ Impl.MlKem.X86_64.wiped1024 c = 49152 := by
  unfold Impl.MlKem.X86_64.wiped1024; split <;> simp

theorem wipedEnc1024_cases (c : Impl.MlKem.X86_64.Callee4) :
    Impl.MlKem.X86_64.wipedEnc1024 c = 32704 ∨ Impl.MlKem.X86_64.wipedEnc1024 c = 49152 := by
  unfold Impl.MlKem.X86_64.wipedEnc1024; split <;> simp

theorem wipedDec1024_cases (c : Impl.MlKem.X86_64.Callee4) :
    Impl.MlKem.X86_64.wipedDec1024 c = 25632 ∨ Impl.MlKem.X86_64.wipedDec1024 c = 49152 := by
  unfold Impl.MlKem.X86_64.wipedDec1024; split <;> simp

theorem wipedKg768_cases (c : Impl.MlKem.X86_64.Callee4) :
    Impl.MlKem.X86_64.wipedKg768 c = 21504 ∨ Impl.MlKem.X86_64.wipedKg768 c = 32768 := by
  unfold Impl.MlKem.X86_64.wipedKg768; split <;> simp

theorem wipedKg1024_cases (c : Impl.MlKem.X86_64.Callee4) :
    Impl.MlKem.X86_64.wipedKg1024 c = 24576 ∨ Impl.MlKem.X86_64.wipedKg1024 c = 49152 := by
  unfold Impl.MlKem.X86_64.wipedKg1024; split <;> simp

theorem wipedEnc768_cases (c : Impl.MlKem.X86_64.Callee4) :
    Impl.MlKem.X86_64.wipedEnc768 c = 20544 ∨ Impl.MlKem.X86_64.wipedEnc768 c = 32768 := by
  unfold Impl.MlKem.X86_64.wipedEnc768; split <;> simp

/-- The level of the cleanup of the functions over `v` and `z`. -/
def level (v : Sample4Impl) (z : ZeroizeImpl) : VecLevel := v.level.join z.level

theorem body_side {v : Sample4Impl} (z : ZeroizeImpl) {c : Prog isa}
    (h : calleeSide c v.level.level 32 = true) : calleeSide c (level v z).level 32 = true :=
  calleeSide_mono (level_join_left _ _) (Nat.le_refl _) h

theorem z_side (v : Sample4Impl) (z : ZeroizeImpl) : calleeSide z.code (level v z).level 0 = true :=
  calleeSide_mono (level_join_right _ _) (Nat.le_refl _) z.side

/-- `encapsH_wiped` without its frame record. -/
theorem encapsH_wiped.body (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.encapsH.body (level v z) v.callee v.suffix z.name z.code)
      (Scrubbed.encapsHContract X86_64.abi 56) 32 :=
  verifiedScrubbedAllFill (api := Scrubbed.encapsHApi)
    { code := Impl.MlKem.X86_64.encapsHW v.callee v.suffix z.name z.code
      verified := Proof.MlKem.X86_64.encapsHW_scrubbed v z
      spSafe := Proof.MlKem.X86_64.encapsHW_spSafe v z } _ (Proof.MlKem.X86_64.encapsHOut _)
    (by unfold Impl.MlKem.X86_64.encapsHW; exact callWipe_fill _ _ _ _ (body_side z v.sides.encapsH) (z_side v z))
    (Nat.zero_le _) (Nat.le_refl _) (ha := stub_r9)

/-- `encapsH_scrubbed`, with the bytes of `scratch` it zeroes (`Scrubbed.encapsHContract`). -/
theorem encapsH_wiped (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.encapsH (level v z) v.callee v.suffix z.name z.code)
      (Scrubbed.encapsHContract X86_64.abi 72) 32 := by
  have hf := fill_facts (b := Impl.MlKem.X86_64.encapsHW v.callee v.suffix z.name z.code)
    (by unfold Impl.MlKem.X86_64.encapsHW; exact callWipe_fill _ _ _ _ (body_side z v.sides.encapsH) (z_side v z)) stub_r9
  exact goFramed_scrubKs (c := Impl.MlKem.X86_64.encapsHW v.callee v.suffix z.name z.code) (n := 56) (encapsH_wiped.body v z)
    (Proof.MlKem.X86_64.encapsHOut _) (Proof.MlKem.X86_64.encapsHW_spSafe v z) hf.1 (Nat.le_refl _) hf.2
    (hsat := by
      exact ⟨encapsHSat 1184 1088 32768, by
        sig_pre [Spec.MlKem.encapsHSig, Spec.MlKem.encapsHSigOf, X86_64.abi, VG.X86_64.argRegs]
        sig_and_intros
        all_goals first | exact encapsHSat_h (ekLen := 1184) (ctLen := 1088) (scr := 32768) (by decide) | rfl | decide | exact Region.disjoint_of_sep (by decide)⟩)

/-- `Spec.MlKem.encapsHApi`'s function as emitted over `v` and `z` meets its contract in
constant time and returns without secret residue. -/
theorem encapsH_scrubbed (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.encapsH (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem.encapsHApi.contract X86_64.abi 72) 32 :=
  Scrubbed.encapsH_spec (encapsH_wiped v z) id

/-- What it leaves in `scratch` is public. -/
theorem encapsH_public (v : Sample4Impl) (z : ZeroizeImpl) :
    Spec.MlKem.encapsHOut.Of X86_64.abi (Impl.MlKem.X86_64.Fn.encapsH (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem.encapsHApi.contract X86_64.abi 72) :=
  Scrubbed.encapsH_public (encapsH_wiped v z)

theorem encapsH_spSafe (v : Sample4Impl) (z : ZeroizeImpl) :
    (Impl.MlKem.X86_64.Fn.encapsH (level v z) v.callee v.suffix z.name z.code).all (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe <| scrubKs_spSafe (Proof.MlKem.X86_64.encapsHW_spSafe v z)

/-- `encaps_wiped` without its frame record. -/
theorem encaps_wiped.body (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.encaps.body (level v z) v.callee v.suffix z.name z.code)
      (Scrubbed.encapsContract X86_64.abi 56
        (Impl.MlKem.X86_64.wipedEnc768 v.callee)) 32 := by
  rcases wipedEnc768_cases v.callee with e | e
  · exact verifiedScrubbedAllFill (api := Scrubbed.encapsApi (Impl.MlKem.X86_64.wipedEnc768 v.callee))
      { code := Impl.MlKem.X86_64.encapsW v.callee v.suffix z.name z.code
        verified := Proof.MlKem.X86_64.encapsW_scrubbed v z
        spSafe := Proof.MlKem.X86_64.encapsW_spSafe v z } _ (Proof.MlKem.X86_64.encapsOut _ _)
      (by unfold Impl.MlKem.X86_64.encapsW; exact callWipe_fillE _ e _ _ (body_side z v.sides.encaps) (z_side v z))
      (Nat.zero_le _) (Nat.le_refl _) (ha := stub_r8z)
  · exact verifiedScrubbedAllFill (api := Scrubbed.encapsApi (Impl.MlKem.X86_64.wipedEnc768 v.callee))
      { code := Impl.MlKem.X86_64.encapsW v.callee v.suffix z.name z.code
        verified := Proof.MlKem.X86_64.encapsW_scrubbed v z
        spSafe := Proof.MlKem.X86_64.encapsW_spSafe v z } _ (Proof.MlKem.X86_64.encapsOut _ _)
      (by unfold Impl.MlKem.X86_64.encapsW; exact callWipe_fillE _ e _ _ (body_side z v.sides.encaps) (z_side v z))
      (Nat.zero_le _) (Nat.le_refl _) (ha := stub_r8)

/-- `encaps_scrubbed`, with the bytes of `scratch` it zeroes (`Scrubbed.encapsContract`). -/
theorem encaps_wiped (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.encaps (level v z) v.callee v.suffix z.name z.code)
      (Scrubbed.encapsContract X86_64.abi 72
        (Impl.MlKem.X86_64.wipedEnc768 v.callee)) 32 := by
  have hf : (Impl.MlKem.X86_64.encapsW v.callee v.suffix z.name z.code).x86_64Depth ≤ 56 ∧
      (UpperLock.inames (Impl.MlKem.X86_64.encapsW v.callee v.suffix z.name z.code)).isEmpty = true := by
    rcases wipedEnc768_cases v.callee with e | e
    · exact fill_facts (by unfold Impl.MlKem.X86_64.encapsW; exact callWipe_fillE _ e _ _ (body_side z v.sides.encaps) (z_side v z)) stub_r8z
    · exact fill_facts (by unfold Impl.MlKem.X86_64.encapsW; exact callWipe_fillE _ e _ _ (body_side z v.sides.encaps) (z_side v z)) stub_r8
  exact goFramed_scrubKs (c := Impl.MlKem.X86_64.encapsW v.callee v.suffix z.name z.code) (n := 56) (encaps_wiped.body v z)
    (Proof.MlKem.X86_64.encapsOut _ _) (Proof.MlKem.X86_64.encapsW_spSafe v z) hf.1 (Nat.le_refl _) hf.2
    (hsat := by
      exact ⟨encapsSat 1184 1088 32768, by
        sig_pre [Spec.MlKem.encapsSig, X86_64.abi, VG.X86_64.argRegs]
        sig_and_intros
        all_goals first | rfl | decide | exact Region.disjoint_of_sep (by decide)⟩)

/-- `Spec.MlKem.encapsApi`'s function as emitted over `v` and `z` meets its contract in
constant time and returns without secret residue. -/
theorem encaps_scrubbed (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.encaps (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem.encapsApi.contract X86_64.abi 72) 32 :=
  Scrubbed.encaps_spec (encaps_wiped v z) id

/-- What it leaves in `scratch` is public. -/
theorem encaps_public (v : Sample4Impl) (z : ZeroizeImpl) :
    Spec.MlKem.encapsOut.Of X86_64.abi (Impl.MlKem.X86_64.Fn.encaps (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem.encapsApi.contract X86_64.abi 72) :=
  Scrubbed.encaps_public (encaps_wiped v z)

theorem encaps_spSafe (v : Sample4Impl) (z : ZeroizeImpl) :
    (Impl.MlKem.X86_64.Fn.encaps (level v z) v.callee v.suffix z.name z.code).all (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe <| scrubKs_spSafe (Proof.MlKem.X86_64.encapsW_spSafe v z)

theorem keyGen1024_spSafe (v : Sample4Impl) (z : ZeroizeImpl) :
    (Impl.MlKem.X86_64.Fn.keyGen1024 (level v z) v.callee v.suffix z.name z.code).all (fun i => !isa.writesSp i) = true :=
  scrubKs_spSafe (Proof.MlKem.X86_64.keyGen1024W_spSafe v z)

/-- `encapsH1024_wiped` without its frame record. -/
theorem encapsH1024_wiped.body (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.encapsH1024.body (level v z) v.callee v.suffix z.name z.code)
      (Scrubbed.encapsH1024Contract X86_64.abi 56
        (Impl.MlKem.X86_64.wiped1024 v.callee)) 32 := by
  rcases wiped1024_cases v.callee with e | e
  · exact verifiedScrubbedAllFill (api := Scrubbed.encapsH1024Api (Impl.MlKem.X86_64.wiped1024 v.callee))
      { code := Impl.MlKem.X86_64.encapsH1024W v.callee v.suffix z.name z.code
        verified := Proof.MlKem.X86_64.encapsH1024W_scrubbed v z
        spSafe := Proof.MlKem.X86_64.encapsH1024W_spSafe v z } _ (Proof.MlKem.X86_64.encapsH1024Out _ _)
      (by unfold Impl.MlKem.X86_64.encapsH1024W; exact callWipe_fillE _ e _ _ (body_side z v.sides.encapsH1024) (z_side v z))
      (Nat.zero_le _) (Nat.le_refl _) (ha := stub_r916)
  · exact verifiedScrubbedAllFill (api := Scrubbed.encapsH1024Api (Impl.MlKem.X86_64.wiped1024 v.callee))
      { code := Impl.MlKem.X86_64.encapsH1024W v.callee v.suffix z.name z.code
        verified := Proof.MlKem.X86_64.encapsH1024W_scrubbed v z
        spSafe := Proof.MlKem.X86_64.encapsH1024W_spSafe v z } _ (Proof.MlKem.X86_64.encapsH1024Out _ _)
      (by unfold Impl.MlKem.X86_64.encapsH1024W; exact callWipe_fillE _ e _ _ (body_side z v.sides.encapsH1024) (z_side v z))
      (Nat.zero_le _) (Nat.le_refl _) (ha := stub_r932)

/-- `encapsH1024_scrubbed`, with the bytes of `scratch` it zeroes (`Scrubbed.encapsH1024Contract`). -/
theorem encapsH1024_wiped (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.encapsH1024 (level v z) v.callee v.suffix z.name z.code)
      (Scrubbed.encapsH1024Contract X86_64.abi 72
        (Impl.MlKem.X86_64.wiped1024 v.callee)) 32 := by
  have hf : (Impl.MlKem.X86_64.encapsH1024W v.callee v.suffix z.name z.code).x86_64Depth ≤ 56 ∧
      (UpperLock.inames (Impl.MlKem.X86_64.encapsH1024W v.callee v.suffix z.name z.code)).isEmpty = true := by
    rcases wiped1024_cases v.callee with e | e
    · exact fill_facts (by unfold Impl.MlKem.X86_64.encapsH1024W; exact callWipe_fillE _ e _ _ (body_side z v.sides.encapsH1024) (z_side v z)) stub_r916
    · exact fill_facts (by unfold Impl.MlKem.X86_64.encapsH1024W; exact callWipe_fillE _ e _ _ (body_side z v.sides.encapsH1024) (z_side v z)) stub_r932
  exact goFramed_scrubKs (c := Impl.MlKem.X86_64.encapsH1024W v.callee v.suffix z.name z.code) (n := 56) (encapsH1024_wiped.body v z)
    (Proof.MlKem.X86_64.encapsH1024Out _ _) (Proof.MlKem.X86_64.encapsH1024W_spSafe v z) hf.1 (Nat.le_refl _) hf.2
    (hsat := by
      exact ⟨encapsHSat 1568 1568 49152, by
        sig_pre [Spec.MlKem1024.encapsHSig, Spec.MlKem.encapsHSigOf, X86_64.abi, VG.X86_64.argRegs]
        sig_and_intros
        all_goals first | exact encapsHSat_h (ekLen := 1568) (ctLen := 1568) (scr := 49152) (by decide) | rfl | decide | exact Region.disjoint_of_sep (by decide)⟩)

/-- `Spec.MlKem1024.encapsHApi`'s function as emitted over `v` and `z` meets its contract in
constant time and returns without secret residue. -/
theorem encapsH1024_scrubbed (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.encapsH1024 (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem1024.encapsHApi.contract X86_64.abi 72) 32 :=
  Scrubbed.encapsH1024_spec (encapsH1024_wiped v z) id

/-- What it leaves in `scratch` is public. -/
theorem encapsH1024_public (v : Sample4Impl) (z : ZeroizeImpl) :
    Spec.MlKem1024.encapsHOut.Of X86_64.abi (Impl.MlKem.X86_64.Fn.encapsH1024 (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem1024.encapsHApi.contract X86_64.abi 72) :=
  Scrubbed.encapsH1024_public (encapsH1024_wiped v z)

theorem encapsH1024_spSafe (v : Sample4Impl) (z : ZeroizeImpl) :
    (Impl.MlKem.X86_64.Fn.encapsH1024 (level v z) v.callee v.suffix z.name z.code).all (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe <| scrubKs_spSafe (Proof.MlKem.X86_64.encapsH1024W_spSafe v z)

/-- `encaps1024_wiped` without its frame record. -/
theorem encaps1024_wiped.body (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.encaps1024.body (level v z) v.callee v.suffix z.name z.code)
      (Scrubbed.encaps1024Contract X86_64.abi 56
        (Impl.MlKem.X86_64.wipedEnc1024 v.callee)) 32 := by
  rcases wipedEnc1024_cases v.callee with e | e
  · exact verifiedScrubbedAllFill (api := Scrubbed.encaps1024Api (Impl.MlKem.X86_64.wipedEnc1024 v.callee))
      { code := Impl.MlKem.X86_64.encaps1024W v.callee v.suffix z.name z.code
        verified := Proof.MlKem.X86_64.encaps1024W_scrubbed v z
        spSafe := Proof.MlKem.X86_64.encaps1024W_spSafe v z } _ (Proof.MlKem.X86_64.encaps1024Out _ _)
      (by unfold Impl.MlKem.X86_64.encaps1024W; exact callWipe_fillE _ e _ _ (body_side z v.sides.encaps1024) (z_side v z))
      (Nat.zero_le _) (Nat.le_refl _) (ha := stub_r816)
  · exact verifiedScrubbedAllFill (api := Scrubbed.encaps1024Api (Impl.MlKem.X86_64.wipedEnc1024 v.callee))
      { code := Impl.MlKem.X86_64.encaps1024W v.callee v.suffix z.name z.code
        verified := Proof.MlKem.X86_64.encaps1024W_scrubbed v z
        spSafe := Proof.MlKem.X86_64.encaps1024W_spSafe v z } _ (Proof.MlKem.X86_64.encaps1024Out _ _)
      (by unfold Impl.MlKem.X86_64.encaps1024W; exact callWipe_fillE _ e _ _ (body_side z v.sides.encaps1024) (z_side v z))
      (Nat.zero_le _) (Nat.le_refl _) (ha := stub_r832)

/-- `encaps1024_scrubbed`, with the bytes of `scratch` it zeroes (`Scrubbed.encaps1024Contract`). -/
theorem encaps1024_wiped (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.encaps1024 (level v z) v.callee v.suffix z.name z.code)
      (Scrubbed.encaps1024Contract X86_64.abi 72
        (Impl.MlKem.X86_64.wipedEnc1024 v.callee)) 32 := by
  have hf : (Impl.MlKem.X86_64.encaps1024W v.callee v.suffix z.name z.code).x86_64Depth ≤ 56 ∧
      (UpperLock.inames (Impl.MlKem.X86_64.encaps1024W v.callee v.suffix z.name z.code)).isEmpty = true := by
    rcases wipedEnc1024_cases v.callee with e | e
    · exact fill_facts (by unfold Impl.MlKem.X86_64.encaps1024W; exact callWipe_fillE _ e _ _ (body_side z v.sides.encaps1024) (z_side v z)) stub_r816
    · exact fill_facts (by unfold Impl.MlKem.X86_64.encaps1024W; exact callWipe_fillE _ e _ _ (body_side z v.sides.encaps1024) (z_side v z)) stub_r832
  exact goFramed_scrubKs (c := Impl.MlKem.X86_64.encaps1024W v.callee v.suffix z.name z.code) (n := 56) (encaps1024_wiped.body v z)
    (Proof.MlKem.X86_64.encaps1024Out _ _) (Proof.MlKem.X86_64.encaps1024W_spSafe v z) hf.1 (Nat.le_refl _) hf.2
    (hsat := by
      exact ⟨encapsSat 1568 1568 49152, by
        sig_pre [Spec.MlKem1024.encapsSig, X86_64.abi, VG.X86_64.argRegs]
        sig_and_intros
        all_goals first | rfl | decide | exact Region.disjoint_of_sep (by decide)⟩)

/-- `Spec.MlKem1024.encapsApi`'s function as emitted over `v` and `z` meets its contract in
constant time and returns without secret residue. -/
theorem encaps1024_scrubbed (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.encaps1024 (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem1024.encapsApi.contract X86_64.abi 72) 32 :=
  Scrubbed.encaps1024_spec (encaps1024_wiped v z) id

/-- What it leaves in `scratch` is public. -/
theorem encaps1024_public (v : Sample4Impl) (z : ZeroizeImpl) :
    Spec.MlKem1024.encapsOut.Of X86_64.abi (Impl.MlKem.X86_64.Fn.encaps1024 (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem1024.encapsApi.contract X86_64.abi 72) :=
  Scrubbed.encaps1024_public (encaps1024_wiped v z)

theorem encaps1024_spSafe (v : Sample4Impl) (z : ZeroizeImpl) :
    (Impl.MlKem.X86_64.Fn.encaps1024 (level v z) v.callee v.suffix z.name z.code).all (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe <| scrubKs_spSafe (Proof.MlKem.X86_64.encaps1024W_spSafe v z)

theorem decaps1024_spSafe (v : Sample4Impl) (z : ZeroizeImpl) :
    (Impl.MlKem.X86_64.Fn.decaps1024 (level v z) v.callee v.suffix z.name z.code).all (fun i => !isa.writesSp i) = true :=
  scrubKs_spSafe (Proof.MlKem.X86_64.decaps1024W_spSafe v z)

end VG.Proof.MlKem.X86_64.KemScrub
