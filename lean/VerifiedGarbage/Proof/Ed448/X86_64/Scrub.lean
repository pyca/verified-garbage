module

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Impl.Ed448.X86_64.PublicKey
import VerifiedGarbage.Proof.Ed448.X86_64.Verify.HashCT
import VerifiedGarbage.Proof.Ed448.X86_64.Verify.CT
public import VerifiedGarbage.Impl.Ed448.X86_64.Verify
import VerifiedGarbage.Proof.Ed448.X86_64.Verify.Verified
import VerifiedGarbage.Proof.X448.X86_64.SqnMul
import VerifiedGarbage.Proof.X448.X86_64.Main
import VerifiedGarbage.Proof.X448.X86_64.Freeze
import VerifiedGarbage.Proof.X448.X86_64.Bits
import VerifiedGarbage.Proof.X448.X86_64.Adx.Sqr
import VerifiedGarbage.Proof.X448.X86_64.Adx.Mul
import VerifiedGarbage.Proof.X448.X86_64.AddSub
import VerifiedGarbage.Proof.X448.Bytes
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Sha3.X86_64.Stream.Pad
import VerifiedGarbage.Proof.Mont.Read
import VerifiedGarbage.Proof.MlKem.X86_64.Rel
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Masked
import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.Pratt
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Bitslice.Lanes
import VerifiedGarbage.Proof.Framework.BitByte
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Ed448.X86_64.Words57
import VerifiedGarbage.Proof.Ed448.X86_64.Wnaf.Write
import VerifiedGarbage.Proof.Ed448.X86_64.Wnaf.Math
import VerifiedGarbage.Proof.Ed448.X86_64.Wnaf.Loop
import VerifiedGarbage.Proof.Ed448.X86_64.Wnaf.Load
import VerifiedGarbage.Proof.Ed448.X86_64.Wnaf.Joint
import VerifiedGarbage.Proof.Ed448.X86_64.Wnaf.Init
import VerifiedGarbage.Proof.Ed448.X86_64.Wnaf.Digit
import VerifiedGarbage.Proof.Ed448.X86_64.Wnaf.Coords
import VerifiedGarbage.Proof.Ed448.X86_64.Window.Table
import VerifiedGarbage.Proof.Ed448.X86_64.Window.Register
import VerifiedGarbage.Proof.Ed448.X86_64.Window.DirectKey
import VerifiedGarbage.Proof.Ed448.X86_64.VerifyMain
import VerifiedGarbage.Proof.Ed448.X86_64.VerifyLoop
import VerifiedGarbage.Proof.Ed448.X86_64.VerifyDecode
import VerifiedGarbage.Proof.Ed448.X86_64.VerifyChecks
import VerifiedGarbage.Proof.Ed448.X86_64.Verify.Hash
import VerifiedGarbage.Proof.Ed448.X86_64.Verify.Calls
import VerifiedGarbage.Proof.Ed448.X86_64.SignCached.Prune
import VerifiedGarbage.Proof.Ed448.X86_64.SignCached.HashCT
import VerifiedGarbage.Proof.Ed448.X86_64.SignCached.Correct
import VerifiedGarbage.Proof.Ed448.X86_64.SignCached.CT
import VerifiedGarbage.Proof.Ed448.X86_64.ScalarVerified
import VerifiedGarbage.Proof.Ed448.X86_64.ScalarMulAdd
import VerifiedGarbage.Proof.Ed448.X86_64.ScalarIO
import VerifiedGarbage.Proof.Ed448.X86_64.Point64.AddSmall
import VerifiedGarbage.Proof.Ed448.X86_64.BaseVerified
import VerifiedGarbage.Proof.Ed448.X86_64.BaseMain
import VerifiedGarbage.Proof.Ed448.X86_64.BaseField
import VerifiedGarbage.Proof.Ed448.X86_64.BaseEncode
import VerifiedGarbage.Proof.Ed448.X86_64.BaseConst
import VerifiedGarbage.Proof.Ed448.Wnaf.Recoding
import VerifiedGarbage.Proof.Ed448.VerifyEq
import VerifiedGarbage.Proof.Ed448.Recover
import VerifiedGarbage.Proof.Ed448.Group.Decode
import VerifiedGarbage.Proof.Ed448.DecodeBytes
import VerifiedGarbage.Proof.Ed448.X86_64.Verify.Correct
import VerifiedGarbage.Proof.Ed448.X86_64.PublicKey.Layout
import VerifiedGarbage.Proof.Sha3.X86_64.Round
import VerifiedGarbage.Proof.Ed448.X86_64.ScalarLit
public import VerifiedGarbage.Impl.Ed448.X86_64.SignCached
import VerifiedGarbage.Proof.Ed448.X86_64.VerifyVerified
import VerifiedGarbage.Proof.Ed448.X86_64.VariantLit
import VerifiedGarbage.Proof.Ed448.X86_64.BaseLit
import VerifiedGarbage.Proof.Ed448.X86_64.VariantVerified
import VerifiedGarbage.Proof.Ed448.X86_64.SignCached.Verified
import VerifiedGarbage.TCB.X86_64.Target
import VerifiedGarbage.Proof.Variants.Curve448Field.X86_64
import VerifiedGarbage.Proof.X448.X86_64.Lit
import VerifiedGarbage.Proof.X448.X86_64.Adx.Lit
import VerifiedGarbage.Proof.Ed448.X86_64.Point64.Lit
import VerifiedGarbage.Proof.Ed448.X86_64.FieldVariant
import VerifiedGarbage.Proof.Ed448.Facts
import VerifiedGarbage.Proof.Ed448.X86_64.PublicKey.Verified
import VerifiedGarbage.Proof.Ed448.X86_64.VariantForLit
public import VerifiedGarbage.TCB.Registration
import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
public import VerifiedGarbage.Spec.Ed448.Contract
public import VerifiedGarbage.Proof.Framework.X86_64.FramedScrub
import VerifiedGarbage.Proof.Framework.X86_64.GoScratch
import VerifiedGarbage.Proof.Framework.X86_64.SatOf
public import VerifiedGarbage.Proof.Framework.X86_64.Scrub
import VerifiedGarbage.Proof.Ed448.WholeLocal

/-!
# Ed448 on x86-64, without secret residue

The postconditions of `vg_ed448_public_key` and `vg_ed448_sign_cached` read
the memory on return only within their outputs, and that of
`vg_ed448_verify` not at all (`X86_64.Scrub.PostOut`): each implementation
returns with its whole stack wiped (`Impl.Scrub.X86_64.scrubAll`).
-/

@[expose] public section

namespace VG.Proof.Ed448.X86_64.Scrub

open VG.X86_64 VG.X86_64.Scrub VG.X86_64.GoFramed
open VG.Proof.Ed448.WholeLocal (bytesAt_congr)

variable (stack : Nat)

theorem publicKeyOut :
    PostOut (Spec.Ed448.publicKeyContract X86_64.abi stack) (Spec.Ed448.publicKeySig.retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [o, sd, sc], _ =>
      simp only [Spec.Ed448.publicKeySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Spec.Ed448.bytesAt m₂ o 57 = _
      rw [bytesAt_congr hb.1]
      exact h

theorem signCachedOut :
    PostOut (Spec.Ed448.signCachedContract X86_64.abi stack) (Spec.Ed448.signCachedSig.retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [o, sd, pk, ctx, cl, msg, len, sc], _ =>
      simp only [Spec.Ed448.signCachedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
      show Spec.Ed448.bytesAt m₂ o 114 = _
      rw [bytesAt_congr hb.1]
      exact h

theorem verifyOut :
    PostOut (Spec.Ed448.verifyContract X86_64.abi stack) (Spec.Ed448.verifySig.retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen _ h => by
    match_len vs, hlen with
    | [_, _, _, _, _, _, _], _ => exact h


/-! ## The functions as emitted -/

theorem publicKey_codeSp (v : Impl.Ed448.X86_64.FieldVariant) :
    (Impl.Ed448.X86_64.publicKeyFor v).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  cases v <;> sp_safe

/-- `vg_ed448_public_key` as emitted (`Impl.Ed448.X86_64.Fn.publicKey`), its cleanup included, meets its contract
in constant time and returns without secret residue. -/
theorem publicKey_scrubbed.body (v : Impl.Ed448.X86_64.FieldVariant) :
    VerifiedScrubbed X86_64.target (Impl.Ed448.X86_64.Fn.publicKey.body v)
      (Spec.Ed448.publicKeyApi.contract X86_64.abi 112) 0 := by
  cases v
  · exact X86_64.Scrub.verifiedScrubbedAll (api := Spec.Ed448.publicKeyApi)
      { code := _
        stack := 112
        verified := Proof.Ed448.X86_64.PublicKey.publicKey_verified (v := .scalar) Proof.Ed448.baseLadder_ok
        spSafe := publicKey_codeSp .scalar } .sse (publicKeyOut _)
  · exact X86_64.Scrub.verifiedScrubbedAll (api := Spec.Ed448.publicKeyApi)
      { code := _
        stack := 112
        verified := Proof.Ed448.X86_64.PublicKey.publicKey_verified (v := .adx) Proof.Ed448.baseLadder_ok
        spSafe := publicKey_codeSp .adx } .sse (publicKeyOut _)

/-- `publicKey_scrubbed.body` in a frame with a record. -/
theorem publicKey_scrubbed (v : Impl.Ed448.X86_64.FieldVariant) :
    VerifiedScrubbed X86_64.target (Impl.Ed448.X86_64.Fn.publicKey v)
      (Spec.Ed448.publicKeyApi.contract X86_64.abi (112 + 16)) 0 := by
  cases v
  · exact X86_64.Scrub.framed_scrubKs (c := (Impl.Ed448.X86_64.publicKeyFor .scalar)) (n := 112) (publicKey_scrubbed.body .scalar)
      (publicKeyOut _) (publicKey_codeSp .scalar) (by lit_decide) (Nat.le_refl _) (by lit_decide)
      (hsat := by exact VG.X86_64.sat_regsOf [] (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))
  · exact X86_64.Scrub.framed_scrubKs (c := (Impl.Ed448.X86_64.publicKeyFor .adx)) (n := 112) (publicKey_scrubbed.body .adx)
      (publicKeyOut _) (publicKey_codeSp .adx) (by lit_decide) (Nat.le_refl _) (by lit_decide)
      (hsat := by exact VG.X86_64.sat_regsOf [] (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem publicKey_spSafe (v : Impl.Ed448.X86_64.FieldVariant) :
    (Impl.Ed448.X86_64.Fn.publicKey v).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.Ed448.X86_64.Fn.publicKey
  refine VG.X86_64.Scrub.framed_spSafe ?_
  unfold Impl.Ed448.X86_64.Fn.publicKey.body
  exact X86_64.Scrub.scrubKs_spSafe (publicKey_codeSp v)

theorem signCached_codeSp (v : Impl.Ed448.X86_64.FieldVariant) :
    (Impl.Ed448.X86_64.SignCached.signCachedFor v).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  cases v <;> sp_safe

/-- `vg_ed448_sign_cached` as emitted (`Impl.Ed448.X86_64.SignCached.Fn.signCached`): its code
called through a forwarding call inside a frame record in Go's shape, then its cleanup
(`goVerifiedScrubbedForwardSideG`). It meets its contract in constant time and returns without
secret residue. -/
theorem signCached_scrubbed (v : Impl.Ed448.X86_64.FieldVariant) :
    VerifiedScrubbed X86_64.target (Impl.Ed448.X86_64.SignCached.Fn.signCached v)
      (Spec.Ed448.signCachedContract X86_64.abi 520) 0 := by
  have hsat := Proof.Ed448.X86_64.SignCached.sat520
  unfold Spec.Ed448.signCachedContract at hsat ⊢
  have hpre : ∀ vs m₁ m₂, vs.length = (Spec.Ed448.signCachedSig.words 64).length →
      (∀ b ∈ Sig.bufs Spec.Ed448.signCachedSig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (Spec.Ed448.signCachedSig.words 64) (fun _out seed pk _context ctxlen _message _len _scratch m =>
        Spec.Ed448.bytesAt m pk 57 = Spec.Ed448.publicKey (Spec.Ed448.bytesAt m seed 57) ∧ ctxlen.toNat ≤ 255) vs m₁ →
      Curry.apply (Spec.Ed448.signCachedSig.words 64) (fun _out seed pk _context ctxlen _message _len _scratch m =>
        Spec.Ed448.bytesAt m pk 57 = Spec.Ed448.publicKey (Spec.Ed448.bytesAt m seed 57) ∧ ctxlen.toNat ≤ 255) vs m₂ :=
    fun vs m₁ m₂ hlen hb h => by
      match_len vs, hlen with
      | [o, sd, pk, ctx, cl, msg, len, sc], _ =>
        simp only [Spec.Ed448.signCachedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
        obtain ⟨h1, h2⟩ := h
        refine ⟨?_, h2⟩
        show Spec.Ed448.bytesAt m₂ pk 57 = Spec.Ed448.publicKey (Spec.Ed448.bytesAt m₂ sd 57)
        rw [bytesAt_congr hb.2.2.1, bytesAt_congr hb.2.1]
        exact h1
  cases v <;>
  · refine goVerifiedScrubbedForwardSideG (lm := Impl.Scrub.X86_64.loopMin) (stack := 472) (bytes := 24) _
      (Proof.Ed448.X86_64.SignCached.signCached_verified
        (Proof.Ed448.X86_64.scalarBaseFor_ok _ Proof.Ed448.baseLadder_ok)
        (Proof.Ed448.X86_64.scalarBaseFor_ct _ Proof.Ed448.baseLadder_ok))
      (by decide) (by decide) ⟨by decide, by decide, by decide⟩ (signCached_codeSp _) (by lit_decide)
      hpre ?_ ?_ hsat (by lit_decide)
    · intro vs m₁ m₂ m' r hlen hb h
      match_len vs, hlen with
      | [o, sd, pk, ctx, cl, msg, len, sc], _ =>
        simp only [Spec.Ed448.signCachedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
        show Spec.Ed448.bytesAt m' o 114 = Spec.Ed448.sign (Spec.Ed448.bytesAt m₂ sd 57)
          (Spec.Ed448.bytesAt m₂ ctx cl.toNat) (Spec.Ed448.bytesAt m₂ msg len.toNat)
        rw [bytesAt_congr hb.2.1, bytesAt_congr hb.2.2.2.1, bytesAt_congr hb.2.2.2.2.1]
        exact h
    · intro vs m m₁ m₂ r hlen _ hb h
      match_len vs, hlen with
      | [o, sd, pk, ctx, cl, msg, len, sc], _ =>
        simp only [Spec.Ed448.signCachedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
        show Spec.Ed448.bytesAt m₂ o 114 = _
        rw [bytesAt_congr hb.1]
        exact h

theorem signCached_spSafe (v : Impl.Ed448.X86_64.FieldVariant) :
    (Impl.Ed448.X86_64.SignCached.Fn.signCached v).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  goFramed_spSafe (X86_64.Scrub.scrubKs_spSafe (forward_spSafeG (signCached_codeSp v)))

theorem verify_codeSp (v : Impl.Ed448.X86_64.FieldVariant) :
    (Impl.Ed448.X86_64.Verify.verifyFor v).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  cases v <;> sp_safe

/-- `vg_ed448_verify` as emitted (`Impl.Ed448.X86_64.Verify.Fn.verify`): its code called
through a forwarding call inside a frame record in Go's shape, then its cleanup
(`goVerifiedScrubbedForwardSideG`). It meets its contract in constant time and returns without
secret residue. -/
theorem verify_scrubbed (v : Impl.Ed448.X86_64.FieldVariant) :
    VerifiedScrubbed X86_64.target (Impl.Ed448.X86_64.Verify.Fn.verify v)
      (Spec.Ed448.verifyContract X86_64.abi 312) 32 := by
  have hsat := Proof.Ed448.X86_64.Verify.verify_sat312
  unfold Spec.Ed448.verifyContract at hsat ⊢
  cases v <;>
  · refine goVerifiedScrubbedForwardSideG (lm := Impl.Scrub.X86_64.loopMinCold) (stack := 280) (bytes := 8) _
      (Proof.Ed448.X86_64.Verify.verify_verified
        (Proof.Ed448.X86_64.verifyEquationFor_ok _ Proof.Ed448.recover_ok Proof.Ed448.verifyEq_ok)
        (Proof.Ed448.X86_64.verifyEquationFor_ct _ Proof.Ed448.recover_ok Proof.Ed448.verifyEq_ok))
      (by decide) (by decide) ⟨by decide, by decide, by decide⟩ (verify_codeSp _) (by lit_decide)
      ?_ ?_ ?_ hsat (by lit_decide) (hleak := ?_)
    · intro vs _ _ hlen _ h
      match_len vs, hlen with
      | [_, _, _, _, _, _, _], _ => exact h
    · intro vs m₁ m₂ m' r hlen hb h
      match_len vs, hlen with
      | [pk, ctx, cl, msg, len, sg, sc], _ =>
        simp only [Spec.Ed448.verifySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
        show r = if Spec.Ed448.verify (Spec.Ed448.bytesAt m₂ pk 57) (Spec.Ed448.bytesAt m₂ ctx cl.toNat)
          (Spec.Ed448.bytesAt m₂ msg len.toNat) (Spec.Ed448.bytesAt m₂ sg 114) then 1 else 0
        rw [bytesAt_congr hb.1, bytesAt_congr hb.2.1, bytesAt_congr hb.2.2.1, bytesAt_congr hb.2.2.2.1]
        exact h
    · intro vs m m₁ m₂ r hlen _ _ h
      match_len vs, hlen with
      | [_, _, _, _, _, _, _], _ => exact h
    · intro vs m₁ m₂ hlen hb
      match_len vs, hlen with
      | [pk, ctx, cl, msg, len, sg, sc], _ =>
        simp only [Spec.Ed448.verifySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
        show (Spec.Ed448.bytesAt m₁ pk 57 ++ Spec.Ed448.bytesAt m₁ ctx cl.toNat ++
            Spec.Ed448.bytesAt m₁ msg len.toNat ++ Spec.Ed448.bytesAt m₁ sg 114).map (·.toNat) =
          (Spec.Ed448.bytesAt m₂ pk 57 ++ Spec.Ed448.bytesAt m₂ ctx cl.toNat ++
            Spec.Ed448.bytesAt m₂ msg len.toNat ++ Spec.Ed448.bytesAt m₂ sg 114).map (·.toNat)
        rw [bytesAt_congr hb.1, bytesAt_congr hb.2.1, bytesAt_congr hb.2.2.1, bytesAt_congr hb.2.2.2.1]

theorem verify_spSafe (v : Impl.Ed448.X86_64.FieldVariant) :
    (Impl.Ed448.X86_64.Verify.Fn.verify v).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  goFramed_spSafe (X86_64.Scrub.scrubKs_spSafe (forward_spSafeG (verify_codeSp v)))

end VG.Proof.Ed448.X86_64.Scrub
