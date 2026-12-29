module

-- separate module: the kernel's evaluation of the cleanup's side conditions, which a registration file may not hold

public import VerifiedGarbage.Proof.SlhDsa.X86_64.SignSha2CT
public import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubSign
public import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubKeyGenSha2
import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubSha2Lit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubSha2Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.ScrubCall

/-!
# SLH-DSA (SHA2) on x86-64: what signing's cleanup needs

`sign` over a variant `V` (`Sha2Impl`), with `forsSign` over its `thash4`
(`forsFn2`), never writes `rsp` but in its frame (`sign2_spSafe`), and
SHA-256's streaming functions over its compression function are what the
cleanup of a function that calls them needs (`upd_side`, `fin_side`,
`init_side`). The entries that call signing as shared code
(`SharedSha2.lean`) use these.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.SignTop

open VG VG.X86_64 VG.X86_64.Scrub
open VG.Spec.SlhDsa
open VG.Impl.Scrub.X86_64 (VecLevel)
open VG.Proof.SlhDsa.X86_64.KeyGen (spSafe_of_nosp)

/-! ## FORS signing over `T` -/

/-- `forsSign` over `T`, as SHA2's `sign` calls it. -/
def forsFn2 (T : Thash4Impl sha2_128s.family sha2_128s.n) {f : Impl.SlhDsa.X86_64.Shake.Fns}
    (ht : f.t4 = T.code) (Lv : Fors.LeavesFn sha2_128s T f.leaves) : ForsFn sha2_128s (Impl.SlhDsa.X86_64.Shake.forsCode sha2_128s f) where
  stack := T.stack + 24
  correct := by
    rw [forsCode_eq T ht]
    exact Fors.fors_correct ⟨KeyGenSha2.famOk_128s, by decide⟩ T Lv _ _ _ (Nat.le_refl _) (by have := T.stack_le; omega)
  ct := by
    rw [forsCode_eq T ht]
    exact Fors.fors_ct ⟨KeyGenSha2.famOk_128s, by decide⟩ T Lv _ _ _ (Nat.le_refl _) (by have := T.stack_le; omega)
  nosp := by
    rw [forsCode_eq T ht]
    exact Fors.fors_nospT ⟨KeyGenSha2.famOk_128s, by decide⟩ T Lv _ _ _
  depth := by
    rw [forsCode_eq T ht, Fors.fors_depth _ _ _ _ _ _ _ Lv.depth]
    have := T.depth_le; omega

/-! ## The stack pointer -/

section
variable {f : Impl.SlhDsa.X86_64.Sha2.Fns} (hI : NoSp f.hs.initC) (hU : NoSp f.hs.updC) (hF : NoSp f.hs.finC)

include hI hU hF in
theorem hashR2_nosp : NoSp (Impl.SlhDsa.X86_64.Sha2.hashR sha2_128s f) := by
  simp only [Impl.SlhDsa.X86_64.Sha2.hashR, Impl.SlhDsa.X86_64.Sha2.hashM, Impl.SlhDsa.X86_64.Sha2.sPieces,
    Impl.SlhDsa.X86_64.Sha2.sInit, Impl.SlhDsa.X86_64.Sha2.sUpd, Impl.SlhDsa.X86_64.Sha2.sFin]
  repeat' (first
    | apply Levels.nosp_seq
    | exact fun i hi => hI i hi
    | exact fun i hi => hU i hi
    | exact fun i hi => hF i hi
    | (apply Levels.nosp_block; decide))

include hI hU hF in
theorem hashD2_nosp : NoSp (Impl.SlhDsa.X86_64.Sha2.hashD sha2_128s f Impl.SlhDsa.X86_64.Shake.fSig) := by
  simp only [Impl.SlhDsa.X86_64.Sha2.hashD, Impl.SlhDsa.X86_64.Sha2.hashM, Impl.SlhDsa.X86_64.Sha2.sPieces,
    Impl.SlhDsa.X86_64.Sha2.sInit, Impl.SlhDsa.X86_64.Sha2.sUpd, Impl.SlhDsa.X86_64.Sha2.sFin]
  repeat' (first
    | apply Levels.nosp_seq
    | exact fun i hi => hI i hi
    | exact fun i hi => hU i hi
    | exact fun i hi => hF i hi
    | (apply Levels.nosp_block; decide))

end

/-- The body of SHA2's frame never writes `rsp` itself. -/
theorem signBody2_nosp (V : Sha2Impl) (set : String) :
    NoSp (Impl.SlhDsa.X86_64.Sha2.signBody sha2_128s (V.fns sha2_128s set)) := by
  have hH := (Proof.Pbkdf2.Md.X86_64.Sha256.ok V.C).stream
  unfold Impl.SlhDsa.X86_64.Sha2.signBody
  refine Levels.nosp_seq (Wots4.nospB ?_) (Levels.nosp_seq (fun i hi => V.C.okS.nosp i hi)
    (Levels.nosp_seq (hashR2_nosp hH.initSp hH.updSp hH.finSp) (Levels.nosp_seq
      (hashD2_nosp hH.initSp hH.updSp hH.finSp)
      (signTail_nosp (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))) KeyGenSha2.sz_128s V.T rfl (V.W _)
        (forsFn2 V.T rfl (V.Lv _)).nosp))))
  kernel_rfl

theorem sign2_spSafe (V : Sha2Impl) (set : String) :
    (Impl.SlhDsa.X86_64.Sha2.sign sha2_128s (V.fns sha2_128s set)).all (fun i => !isa.writesSp i) = true :=
  signWith_spSafe (signBody2_nosp V set)

/-! ## What the cleanup of their callers needs of the streaming functions -/

theorem upd_side {so : Nat} (hso : Proof.Pbkdf2.Md.X86_64.Sha256.SoOk so) {k : Nat} {nm : String} {c : Prog isa}
    (hc : calleeSide c k 0 = true) :
    calleeSide (Impl.MdStream.X86_64.update (Proof.Sha256.X86_64.Stream.paramsS so) nm c) k 16 = true := by
  rcases hso with rfl | rfl | rfl
  · exact calleeSide_of_fill (a := stubU0) (ks := 0) (n := fun _ => 0) (by fill_calls) (Nat.zero_le _) (by lit_decide)
  · exact calleeSide_of_fill (a := stubU112) (ks := 0) (n := fun _ => 0) (by fill_calls) (Nat.zero_le _)
      (by lit_decide)
  · exact calleeSide_of_fill (a := stubU560) (ks := 0) (n := fun _ => 0) (by fill_calls) (Nat.zero_le _)
      (by lit_decide)

theorem fin_side {so : Nat} (hso : Proof.Pbkdf2.Md.X86_64.Sha256.SoOk so) {k : Nat} {nm : String} {c : Prog isa}
    (hc : calleeSide c k 0 = true) :
    calleeSide (Impl.MdStream.X86_64.finalize (Proof.Sha256.X86_64.Stream.paramsS so) nm c) k 16 = true := by
  rcases hso with rfl | rfl | rfl
  · exact calleeSide_of_fill (a := stubF0) (ks := 0) (n := fun _ => 0) (by fill_calls) (Nat.zero_le _) (by lit_decide)
  · exact calleeSide_of_fill (a := stubF112) (ks := 0) (n := fun _ => 0) (by fill_calls) (Nat.zero_le _)
      (by lit_decide)
  · exact calleeSide_of_fill (a := stubF560) (ks := 0) (n := fun _ => 0) (by fill_calls) (Nat.zero_le _)
      (by lit_decide)

theorem init_side (k : Nat) : calleeSide Impl.Sha256.X86_64.Stream.init k 16 = true :=
  calleeSide_of_fill (ks := 0) (n := fun _ => 0) (Fill.refl _) (Nat.zero_le _) (by lit_decide)

end VG.Proof.SlhDsa.X86_64.SignTop
