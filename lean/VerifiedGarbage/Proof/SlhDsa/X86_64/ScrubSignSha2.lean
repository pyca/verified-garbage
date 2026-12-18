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
# SLH-DSA (SHA2) on x86-64: signing without secret residue

`sign` over a variant `V` (`Sha2Impl`), with `forsSign` over its `thash4`
(`forsFn2`) and SHA-256's streaming functions with its compression function,
meets `signContract` in constant time; as emitted
(`Impl.SlhDsa.X86_64.Fn.signSha2`), with the 120 bytes below its stack
pointer wiped and the registers cleared at its `thash4`'s level, it returns
without secret residue: its code is its code over the stub
`KeyGenSha2.stubFns` (`ScrubSha2Lit.lean`), with the variant's where it
calls them (`Fill`), the streaming functions' from the compression
function's (`stream_side`).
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
    (ht : f.t4 = T.code) : ForsFn sha2_128s (Impl.SlhDsa.X86_64.Shake.forsCode sha2_128s f) where
  stack := T.stack + 24
  correct := by
    rw [forsCode_eq T ht]
    exact Fors.fors_correct ⟨KeyGenSha2.famOk_128s, by decide⟩ T _ _ (Nat.le_refl _) (by have := T.stack_le; omega)
  ct := by
    rw [forsCode_eq T ht]
    exact Fors.fors_ct ⟨KeyGenSha2.famOk_128s, by decide⟩ T _ _ (Nat.le_refl _) (by have := T.stack_le; omega)
  nosp := by
    rw [forsCode_eq T ht]
    exact Fors.fors_nospT ⟨KeyGenSha2.famOk_128s, by decide⟩ T _ _
  depth := by
    rw [forsCode_eq T ht, Fors.fors_depth]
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
  refine Levels.nosp_seq (Levels.nosp_block ?_) (Levels.nosp_seq (fun i hi => V.C.okS.nosp i hi)
    (Levels.nosp_seq (hashR2_nosp hH.initSp hH.updSp hH.finSp) (Levels.nosp_seq
      (hashD2_nosp hH.initSp hH.updSp hH.finSp)
      (signTail_nosp (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))) KeyGenSha2.sz_128s V.T rfl
        (forsFn2 V.T rfl).nosp))))
  kernel_rfl

theorem sign2_spSafe (V : Sha2Impl) (set : String) :
    (Impl.SlhDsa.X86_64.Sha2.sign sha2_128s (V.fns sha2_128s set)).all (fun i => !isa.writesSp i) = true :=
  signWith_spSafe (signBody2_nosp V set)

/-! ## Without secret residue -/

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

/-- `sign` over the variant `V`, verified. -/
theorem sign2_verifiedV (V : Sha2Impl) (set : String) :
    Verified X86_64.target (Impl.SlhDsa.X86_64.Sha2.sign sha2_128s (V.fns sha2_128s set))
      (Spec.SlhDsa.signContract sha2_128s X86_64.abi 120) :=
  sign2_verified V.T rfl (forsFn2 V.T rfl) V.hso V.C.okS V.C.mxcsr (Proof.Pbkdf2.Md.X86_64.Sha256.ok V.C).stream rfl
    (by show V.C.callee.so + 48 ≤ 1024; have := V.hso; omega) rfl rfl (fun _ => rfl)
    (by have := V.T.stack_le; omega) (by show V.T.stack + 24 + 80 ≤ 120; have := V.T.stack_le; omega) (by decide)

theorem sign2_scrubbed (V : Sha2Impl) :
    VerifiedScrubbed target (Impl.SlhDsa.X86_64.Fn.signSha2 V.T.level sha2_128s (V.fns sha2_128s "128s"))
      (signSha2_128sApi.contract X86_64.abi 152) 32 := by
  have := V.T.side
  have := VG.Proof.SlhDsa.X86_64.calleeSide_mono (n := 16) V.side
  have := upd_side V.C.hso (nm := V.C.callee.name) V.side
  have := fin_side V.C.hso (nm := V.C.callee.name) V.side
  have := init_side V.T.level.level
  have hf : Fill V.T.level.level (fun _ => 16) stubS2_128s
      (Impl.SlhDsa.X86_64.Sha2.sign sha2_128s (V.fns sha2_128s "128s")) := by fill_calls
  exact verifiedScrubbedAllFillA (api := signSha2_128sApi)
    { suffix := V.T.sfx
      code := Impl.SlhDsa.X86_64.Sha2.sign sha2_128s (V.fns sha2_128s "128s")
      verified := sign2_verifiedV V "128s"
      spSafe := sign2_spSafe V "128s" }
    V.T.level (ks := VecLevel.sse.level) (fun n => signOut sha2_128s n) hf (by cases V.T.level <;> decide)
    (Nat.le_refl _) (by exact sign_saveFacts par_128s _ _) (ha := by lit_decide)

theorem sign2_spSafeFn (V : Sha2Impl) :
    (Impl.SlhDsa.X86_64.Fn.signSha2 V.T.level sha2_128s (V.fns sha2_128s "128s")).all
      (fun i => !isa.writesSp i) = true :=
  withSaveArgs_spSafe (scrubKs_spSafe (sign2_spSafe V "128s"))

end VG.Proof.SlhDsa.X86_64.SignTop
