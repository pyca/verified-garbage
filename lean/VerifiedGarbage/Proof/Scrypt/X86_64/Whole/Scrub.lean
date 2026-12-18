module

public import VerifiedGarbage.Proof.Scrypt.X86_64.Whole.Verified
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubCall
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubSavedArgs
import VerifiedGarbage.Proof.AesGcm.Scratch
public import VerifiedGarbage.Impl.Scrypt.X86_64.Fn
import VerifiedGarbage.Proof.Scrypt.X86_64.Lit
import VerifiedGarbage.Proof.Sha256.X86_64.Lit
import VerifiedGarbage.Proof.Framework.Lit

/-!
# `vg_scrypt` without secret residue (x86-64)

`vg_scrypt` over any implementation of ROMix (`RMImpl`) and of SHA-256's
compression function (`Proof.Sha256.X86_64.Compress`), followed by its
cleanup, which wipes its whole frame (`Impl.Scrypt.X86_64.Fn.scrypt`). Its
code is its code over a stub (`stubCode`), with the implementations' code
where it calls them (`scrypt_fill`): the kernel evaluates what the cleanup
needs of the stub once for each size of the compression function's scratch
space, which moves offsets in PBKDF2's code (`stub_side`), and each
implementation proves what it needs of its own code where it is defined
(`RMImpl.side`, `Compress.side`).
-/

@[expose] public section

namespace VG.Proof.Scrypt.X86_64.Whole

open VG.X86_64 VG.X86_64.Scrub VG.Impl.Pbkdf2.Md.X86_64 VG.Impl.Scrub.X86_64

/-- SHA-256's functions as PBKDF2 calls them, over a stub of the compression
function with `so` bytes of scratch space, and of `init`. -/
def stubHash (so : Nat) : Hash :=
  { P := Proof.Sha256.X86_64.Stream.paramsS so, D := 32, W := Hash.wOf (Proof.Sha256.X86_64.Stream.paramsS so),
    compN := "", compC := .block [], initN := "", initC := .block [], updN := "", finN := "",
    hmacInitN := "", hmacFinN := "", iterN := "" }

/-- `vg_scrypt`'s code over stubs of ROMix (called as `romix`) and of
SHA-256's compression function with `so` bytes of scratch space. -/
def stubCode (so : Nat) : Prog isa := Impl.Scrypt.X86_64.scrypt "romix" (.block []) "" (stubHash so).pbkdf2

/-- The stack the implementations `vg_scrypt` calls need: ROMix's 8 bytes,
SHA-256's compression function and `init` none. -/
def stubStack : String → Nat := fun s => if s = "romix" then 8 else 0

theorem init_side : calleeSide Impl.Sha256.X86_64.Stream.init VecLevel.sse.level 0 = true := by lit_decide

/-- `vg_scrypt`'s code over `R` and `c` is its code over the stub with the
same scratch space, with theirs where it calls them. -/
theorem scrypt_fill (c : Proof.Sha256.X86_64.Compress) (R : RMImpl) {k : Nat} {so : Nat} (hso : c.callee.so = so)
    (hr : calleeSide R.code k 8 = true) (hc : calleeSide c.callee.code k 0 = true)
    (hi : calleeSide Impl.Sha256.X86_64.Stream.init k 0 = true) :
    Fill k stubStack (stubCode so) (Impl.Scrypt.X86_64.scrypt R.name R.code (pbkName c) (pbkOf c)) := by
  unfold stubCode pbkOf
  have : Proof.Pbkdf2.Md.X86_64.Sha256.hash c =
      { P := Proof.Sha256.X86_64.Stream.paramsS so, D := 32, W := Hash.wOf (Proof.Sha256.X86_64.Stream.paramsS so),
        compN := c.callee.name, compC := c.callee.code, initN := "vg_sha256_init_core",
        initC := Impl.Sha256.X86_64.Stream.init, updN := "vg_sha256_update_scratch" ++ c.suffix,
        finN := "vg_sha256_finalize_scratch" ++ c.suffix, hmacInitN := "vg_hmac_sha256_init_scratch" ++ c.suffix,
        hmacFinN := "vg_hmac_sha256_finalize_scratch" ++ c.suffix,
        iterN := "vg_pbkdf2_hmac_sha256_iterate" ++ c.suffix,
        hmacInitAnyN := "vg_hmac_sha256_init_any_scratch" ++ c.suffix } := by
    simp only [Proof.Pbkdf2.Md.X86_64.Sha256.hash, hso]
  rw [this]
  fill_calls

theorem stub_side0 : stubSide (stubCode 0) VecLevel.sse.level stubStack 88 [] = true := by lit_decide
theorem stub_side112 : stubSide (stubCode 112) VecLevel.sse.level stubStack 88 [] = true := by lit_decide
theorem stub_side560 : stubSide (stubCode 560) VecLevel.sse.level stubStack 88 [] = true := by lit_decide

/-- `vg_scrypt` over `R` and `c`, before its cleanup. -/
def plain (c : Proof.Sha256.X86_64.Compress) (R : RMImpl) : Unscrubbed Spec.Scrypt.scryptApi target where
  suffix := c.suffix ++ R.suffix
  code := Impl.Scrypt.X86_64.scrypt R.name R.code (pbkName c) (pbkOf c)
  stack := 88
  verified := scrypt_verified c R
  spSafe := scrypt_spSafe c R

/-! ## The frame that saves `rbp` and copies the stack arguments -/

private theorem bytesAt_locA {m₁ m₂ : Mem} {p : Addr} {n : Nat}
    (h : ∀ a, Region.Contains ⟨p, n⟩ a 1 → m₁ a = m₂ a) : Spec.Scrypt.bytesAt m₂ p n = Spec.Scrypt.bytesAt m₁ p n := by
  unfold Spec.Scrypt.bytesAt
  exact List.map_congr_left fun i hi => VG.Proof.AesGcm.agree_of h i (List.mem_range.mp hi)

theorem scryptPre_localA : PreLocalA Spec.Scrypt.scryptSig (fun _password _passwordLen _salt _saltLen r _b blen _v vlen
    _scratch slen _out outLen _m =>
      0 < r.toNat ∧ blen.toNat % r.toNat = 0 ∧ vlen.toNat % r.toNat = 0 ∧
        Spec.Scrypt.valid (vlen.toNat / r.toNat) r.toNat (blen.toNat / r.toNat) outLen.toNat ∧
        outLen.toNat ≤ (2 ^ 32 - 1) * 32 ∧ slen.toNat = r.toNat + 16) :=
  PreLocalA.of fun vs m₁ m₂ hlen _ h => by
    match vs, hlen with
    | [pw, pwLen, salt, saltLen, r, b, blen, v, vlen, sc, slen, out, outLen], _ => exact h

theorem scryptPost_localA : PostLocalA Spec.Scrypt.scryptSig (fun password passwordLen salt saltLen r _b blen _v vlen
    _scratch _slen out outLen m m' _ =>
      Spec.Scrypt.scrypt (Spec.Scrypt.bytesAt m password passwordLen.toNat) (Spec.Scrypt.bytesAt m salt saltLen.toNat)
        (vlen.toNat / r.toNat) r.toNat (blen.toNat / r.toNat) outLen.toNat =
        some (Spec.Scrypt.bytesAt m' out outLen.toNat)) :=
  PostLocalA.of fun vs m₁ m₂ m' _ hlen hb h => by
    match vs, hlen with
    | [pw, pwLen, salt, saltLen, r, b, blen, v, vlen, sc, slen, out, outLen], _ =>
      simp only [Spec.Scrypt.scryptSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
      replace h : Spec.Scrypt.scrypt (Spec.Scrypt.bytesAt m₁ pw pwLen.toNat) (Spec.Scrypt.bytesAt m₁ salt saltLen.toNat)
          (vlen.toNat / r.toNat) r.toNat (blen.toNat / r.toNat) outLen.toNat =
          some (Spec.Scrypt.bytesAt m' out outLen.toNat) := h
      show Spec.Scrypt.scrypt (Spec.Scrypt.bytesAt m₂ pw pwLen.toNat) (Spec.Scrypt.bytesAt m₂ salt saltLen.toNat)
          (vlen.toNat / r.toNat) r.toNat (blen.toNat / r.toNat) outLen.toNat =
          some (Spec.Scrypt.bytesAt m' out outLen.toNat)
      rw [bytesAt_locA hb.1, bytesAt_locA hb.2.1]
      exact h

theorem scryptLeak_localA : Sig.LeakLocal 64 Spec.Scrypt.scryptSig (some fun password passwordLen salt saltLen r _b blen
    _v vlen _scratch _slen _out _outLen m =>
      (Spec.Scrypt.blocks (Spec.Scrypt.bytesAt m password passwordLen.toNat) (Spec.Scrypt.bytesAt m salt saltLen.toNat)
        r.toNat (blen.toNat / r.toNat)).flatMap (Spec.Scrypt.roMixIndices r.toNat (vlen.toNat / r.toNat))) :=
  fun vs m₁ m₂ hlen hb => by
    match vs, hlen with
    | [pw, pwLen, salt, saltLen, r, b, blen, v, vlen, sc, slen, out, outLen], _ =>
      simp only [Spec.Scrypt.scryptSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
      show (Spec.Scrypt.blocks (Spec.Scrypt.bytesAt m₁ pw pwLen.toNat) (Spec.Scrypt.bytesAt m₁ salt saltLen.toNat)
          r.toNat (blen.toNat / r.toNat)).flatMap (Spec.Scrypt.roMixIndices r.toNat (vlen.toNat / r.toNat)) =
        (Spec.Scrypt.blocks (Spec.Scrypt.bytesAt m₂ pw pwLen.toNat) (Spec.Scrypt.bytesAt m₂ salt saltLen.toNat)
          r.toNat (blen.toNat / r.toNat)).flatMap (Spec.Scrypt.roMixIndices r.toNat (vlen.toNat / r.toNat))
      rw [bytesAt_locA hb.1, bytesAt_locA hb.2.1]

/-- What the frame that saves `rbp` and copies `vg_scrypt`'s seven stack
arguments needs of its contract. -/
theorem scrypt_saveFacts : SaveArgsFacts Spec.Scrypt.scryptApi 88 72 where
  uniform := ⟨_, _, _, fun _ => rfl, scryptPre_localA, scryptPost_localA, Sig.LeakLocal.toL scryptLeak_localA⟩
  args := (by decide : 6 ≤ (Spec.Scrypt.scryptSig.words 64).length ∧ 0 < nStack Spec.Scrypt.scryptSig)
  frame := (by decide : 8 * nStack Spec.Scrypt.scryptSig + 8 ≤ 72 ∧ 72 < 4096 ∧ 72 % 16 = 8)
  sat := scrypt_satA

/-- `Spec.Scrypt.scryptApi`'s function as emitted over `R` and `c`
(`Impl.Scrypt.X86_64.Fn.scrypt`), its cleanup at the higher of their levels,
in a frame that saves `rbp` and copies its stack arguments, meets its
contract in constant time and returns without secret residue. -/
theorem scrypt_scrubbed (c : Proof.Sha256.X86_64.Compress) (R : RMImpl) :
    VerifiedScrubbed target
      (Impl.Scrypt.X86_64.Fn.scrypt (c.level.join R.level) R.name R.code (pbkName c) (pbkOf c))
      (Spec.Scrypt.scryptApi.contract X86_64.abi 168) 0 := by
  have hk₁ := level_join_left c.level R.level
  have hk₂ := level_join_right c.level R.level
  have hr := calleeSide_mono hk₂ (Nat.le_refl _) R.side
  have hc := calleeSide_mono hk₁ (Nat.le_refl _) c.side
  have hi : calleeSide Impl.Sha256.X86_64.Stream.init (c.level.join R.level).level 0 = true :=
    calleeSide_mono (Nat.zero_le _) (Nat.le_refl _) init_side
  have hs : VecLevel.sse.level ≤ (c.level.join R.level).level := Nat.zero_le _
  rcases c.hso with h | h | h
  · exact verifiedScrubbedAllFillA (plain c R) _ (fun _ => scrypt_postOut _) (scrypt_fill c R h hr hc hi) hs
      (Nat.le_refl _) scrypt_saveFacts (ha := stub_side0)
  · exact verifiedScrubbedAllFillA (plain c R) _ (fun _ => scrypt_postOut _) (scrypt_fill c R h hr hc hi) hs
      (Nat.le_refl _) scrypt_saveFacts (ha := stub_side112)
  · exact verifiedScrubbedAllFillA (plain c R) _ (fun _ => scrypt_postOut _) (scrypt_fill c R h hr hc hi) hs
      (Nat.le_refl _) scrypt_saveFacts (ha := stub_side560)

theorem scrypt_spSafeFn (c : Proof.Sha256.X86_64.Compress) (R : RMImpl) :
    (Impl.Scrypt.X86_64.Fn.scrypt (c.level.join R.level) R.name R.code (pbkName c) (pbkOf c)).all
      (fun i => !isa.writesSp i) = true :=
  withSaveArgs_spSafe (scrubKs_spSafe (scrypt_spSafe c R))

end VG.Proof.Scrypt.X86_64.Whole
