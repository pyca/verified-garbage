module

public import VerifiedGarbage.Proof.Scrypt.X86_64.Whole.Verified
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubCall
public import VerifiedGarbage.Proof.Framework.X86_64.GoScratch
import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Impl.Scrypt.X86_64.Fn
import VerifiedGarbage.Proof.Scrypt.X86_64.Lit
import VerifiedGarbage.Proof.Sha256.X86_64.Lit
import VerifiedGarbage.Proof.Framework.Lit

/-!
# `vg_scrypt` without secret residue (x86-64)

`vg_scrypt` over any implementation of ROMix (`RMImpl`) and of SHA-256's
compression function (`Proof.Sha256.X86_64.Compress`), followed by its
cleanup, which wipes its whole frame, inside a frame record in Go's shape,
from which a forwarding call copies its stack arguments
(`Impl.Scrypt.X86_64.Fn.scrypt`, `goVerifiedScrubbedForwardG`). Its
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

/-- The bytes at `p` of two memories that agree on the region of `n`
elements of `e` there. -/
private theorem bytesAt_agree {m₁ m₂ : Mem} {p : Addr} {n : BitVec 64} {e : Elem}
    (he : 1 ≤ e.size) (h : ∀ a, Region.Contains ⟨p, n.toNat * e.size⟩ a 1 → m₁ a = m₂ a) :
    Spec.Scrypt.bytesAt m₁ p n.toNat = Spec.Scrypt.bytesAt m₂ p n.toNat := by
  unfold Spec.Scrypt.bytesAt
  refine List.map_congr_left fun i hi => ?_
  have hin := List.mem_range.mp hi
  have hle := Nat.le_mul_of_pos_right n.toNat he
  by_cases hw : n.toNat * e.size < 2 ^ 64
  · exact h _ (Offset.contains_base _ (by omega_using [hin, hle]) (by omega_using [hin, hle, hw]))
  · exact h _ (by
      simp only [Region.Contains]
      have := (p + BitVec.ofNat 64 i - p).isLt
      omega_using [hw, this])

/-- A state satisfying the precondition with the 168 bytes of stack of the
function as emitted. -/
theorem scrypt_sat168 : ∃ s, (Spec.Scrypt.scryptContract X86_64.abi 168).pre s :=
  ⟨satState, by
    sig_sat_check [Spec.Scrypt.scryptContract, Spec.Scrypt.scryptSig, X86_64.abi, X86_64.argRegs,
      _root_.List.range, _root_.List.range.loop, List.append_eq, satState]⟩

/-- `vg_scrypt` as emitted, from the facts of its code over the stub
(`hf`, `ha`): its code called through a forwarding call in a Go-shaped frame
record (`goVerifiedScrubbedForwardG`), whose contract's pre- and
postcondition and leak read the memory on entry only within its buffers. -/
theorem scrypt_forward (c : Proof.Sha256.X86_64.Compress) (R : RMImpl) {so : Nat}
    (hf : Fill (c.level.join R.level).level stubStack (stubCode so)
      (Impl.Scrypt.X86_64.scrypt R.name R.code (pbkName c) (pbkOf c)))
    (ha : stubSide (stubCode so) VecLevel.sse.level stubStack 88 [] = true) :
    VerifiedScrubbed target
      (Impl.Scrypt.X86_64.Fn.scrypt (c.level.join R.level) R.name R.code (pbkName c) (pbkOf c))
      (Spec.Scrypt.scryptContract X86_64.abi 168) 0 := by
  have hv := scrypt_verified c R
  have hsat := scrypt_sat168
  unfold Spec.Scrypt.scryptContract at hv hsat ⊢
  refine goVerifiedScrubbedForwardG (lm := loopMin) (stack := 88) (bytes := 56) _ hv (by decide) (by decide)
    ⟨by decide, by decide, by decide⟩ (scrypt_spSafe c R) hf (Nat.zero_le _) (Nat.le_refl _) ?_ ?_ ?_ hsat ?_
    (ha := ha)
  · intro vs _ _ hlen _ h
    iterate 13
      obtain ⟨_, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
      replace hlen := Nat.succ.inj hlen
    obtain rfl := List.eq_nil_of_length_eq_zero hlen
    exact h
  · intro vs m₁ m₂ m' ret hlen hb h
    obtain ⟨pw, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 12) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨pwLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨salt, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨saltLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨r, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    iterate 7
      obtain ⟨_, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
      replace hlen := Nat.succ.inj hlen
    obtain ⟨outLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain rfl := List.eq_nil_of_length_eq_zero hlen
    simp only [Spec.Scrypt.scryptSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hb
    show Spec.Scrypt.scrypt (Spec.Scrypt.bytesAt m₂ pw pwLen.toNat) (Spec.Scrypt.bytesAt m₂ salt saltLen.toNat)
        _ _ _ _ = _
    rw [← bytesAt_agree (by decide) hb.1, ← bytesAt_agree (by decide) hb.2.1]
    exact h
  · intro vs m m₁ m₂ ret hlen _ hb h
    obtain ⟨pw, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 12) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨pwLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨salt, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨saltLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨r, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    iterate 7
      obtain ⟨_, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
      replace hlen := Nat.succ.inj hlen
    obtain ⟨outLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain rfl := List.eq_nil_of_length_eq_zero hlen
    simp only [Spec.Scrypt.scryptSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hb
    have hby := bytesAt_agree (by decide) hb.2.2.2.2.2
    replace h : Spec.Scrypt.scrypt _ _ _ _ _ _ = some (Spec.Scrypt.bytesAt m₁ _ outLen.toNat) := h
    exact h.trans (congrArg some hby)
  · intro vs m₁ m₂ hlen hb
    obtain ⟨pw, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 12) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨pwLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨salt, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨saltLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨r, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    iterate 7
      obtain ⟨_, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
      replace hlen := Nat.succ.inj hlen
    obtain ⟨outLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain rfl := List.eq_nil_of_length_eq_zero hlen
    simp only [Spec.Scrypt.scryptSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hb
    show List.flatMap _ (Spec.Scrypt.blocks (Spec.Scrypt.bytesAt m₁ pw pwLen.toNat)
        (Spec.Scrypt.bytesAt m₁ salt saltLen.toNat) _ _) = List.flatMap _ (Spec.Scrypt.blocks
        (Spec.Scrypt.bytesAt m₂ pw pwLen.toNat) (Spec.Scrypt.bytesAt m₂ salt saltLen.toNat) _ _)
    rw [bytesAt_agree (by decide) hb.1, bytesAt_agree (by decide) hb.2.1]

/-- `Spec.Scrypt.scryptApi`'s function as emitted over `R` and `c`
(`Impl.Scrypt.X86_64.Fn.scrypt`), its cleanup at the higher of their levels,
meets its contract in constant time and returns without secret residue. -/
theorem scrypt_scrubbed (c : Proof.Sha256.X86_64.Compress) (R : RMImpl) :
    VerifiedScrubbed target
      (Impl.Scrypt.X86_64.Fn.scrypt (c.level.join R.level) R.name R.code (pbkName c) (pbkOf c))
      (Spec.Scrypt.scryptContract X86_64.abi 168) 0 := by
  have hk₁ := level_join_left c.level R.level
  have hk₂ := level_join_right c.level R.level
  have hr := calleeSide_mono hk₂ (Nat.le_refl _) R.side
  have hc := calleeSide_mono hk₁ (Nat.le_refl _) c.side
  have hi : calleeSide Impl.Sha256.X86_64.Stream.init (c.level.join R.level).level 0 = true :=
    calleeSide_mono (Nat.zero_le _) (Nat.le_refl _) init_side
  rcases c.hso with h | h | h
  · exact scrypt_forward c R (scrypt_fill c R h hr hc hi) stub_side0
  · exact scrypt_forward c R (scrypt_fill c R h hr hc hi) stub_side112
  · exact scrypt_forward c R (scrypt_fill c R h hr hc hi) stub_side560

theorem scrypt_spSafeFn (c : Proof.Sha256.X86_64.Compress) (R : RMImpl) :
    (Impl.Scrypt.X86_64.Fn.scrypt (c.level.join R.level) R.name R.code (pbkName c) (pbkOf c)).all
      (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe (scrubKs_spSafe (forward_spSafeG (scrypt_spSafe c R)))

end VG.Proof.Scrypt.X86_64.Whole
