module

public import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
public import VerifiedGarbage.Impl.AesCbc.X86_64.Fn
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubCall
public import VerifiedGarbage.Proof.Framework.X86_64.FramedScrub
public import VerifiedGarbage.Proof.Framework.X86_64.FramedRec
public import VerifiedGarbage.Proof.Modes.Local
import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Proof.AesCbc.Wipe
public import VerifiedGarbage.Proof.AesCbc.X86_64.Caller
public import VerifiedGarbage.Proof.AesCbc.X86_64.Vaes512Decrypt
public import VerifiedGarbage.Proof.Framework.X86_64.CallWipe
public import VerifiedGarbage.Proof.Zeroize.X86_64Impl
import VerifiedGarbage.Proof.Framework.X86_64.StackScratch
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Framework.X86_64.Scrub

/-!
# AES-CBC on x86-64, zeroing the scratch it writes

Each implementation of `vg_aes_cbc_encrypt` and `vg_aes_cbc_decrypt` that
writes its `scratch` buffer is called by `callWipe`, as the internal function
`vg_aes_cbc_{en,de}crypt_unwiped<suffix>`, which then zeroes the bytes it may
write (`decWrites`: 224 for the loops in AES-NI or VAES registers, which
write nothing past them, all 2176 for the others) with an implementation of
`vg_zeroize` (`ZeroizeImpl`, `vg_zeroize_avx` for the code that needs AVX
already). The loop in AES-NI registers that encrypts writes none of
`scratch`, and is not wrapped.

Each implementation is proven against a contract that says which bytes of
`scratch` it leaves zero (`*_verified`, `wipedContract`): the bytes it may write
are (`Verified.callWipeTail'`), and the others it did not write
(`Verified.cbc_tail_of_written`, from its `written` bound). So as emitted
(`*_wipes`) it meets the contract of `Spec/Cbc/`, that each byte of `scratch` is
unchanged or zero (`*_scrubbed`), and which bytes are zero is public (`*_public`).

Which are emitted, for each implementation `v` of the blocks functions and
`z` of `vg_zeroize` (`Artifacts/AesCbc/X86_64.lean`). Encryption: none for
VAES (`Caller.vaes`), whose encryption is AES-NI's loop; that loop, which
writes no `scratch` and uses no stack, unwrapped, once (with the `z` of no
suffix), followed by `Impl.Scrub.X86_64.scrubAll` of no stack; and
otherwise the call wiped with each `z`, named by both suffixes.
Decryption: for VAES, the call wiped with the `z` that has a suffix (the
one that needs AVX, as VAES's code does), named by `v`'s suffix alone;
otherwise the call wiped with each `z`, named by both suffixes.
-/

@[expose] public section

namespace VG.Proof.AesCbc.X86_64.Wiped

open VG VG.X86_64 VG.Proof.Aes.X86_64 VG.Proof.AesCbc.Wipe VG.Proof.Zeroize.X86_64 VG.X86_64.Scrub

/-- A call of `name`, whose code is `body`, then of the zeroize function `z`
on the first `n` bytes of `scratch` (the sixth argument, in `r9`). -/
def wiped (z : ZeroizeImpl) (n : Nat) (name : String) (body : Prog isa) : Prog isa :=
  Impl.CallWipe.X86_64.callWipe .r9 n name body z.name z.code

theorem wiped_spSafe {z : ZeroizeImpl} {n : Nat} {name : String} {body : Prog isa}
    (h : body.all (fun i => !isa.writesSp i) = true) :
    (wiped z n name body).all (fun i => !isa.writesSp i) = true :=
  callWipe_spSafe h z.spSafe

theorem sat (P : Spec.Cbc.aesSig.Post 64) :
    ∃ s, (Spec.Cbc.aesSig.contract abi (pre 64) P false 32 none).pre s := by
  implies_sat [Spec.Cbc.aesSig, pre, X86_64.abi, X86_64.argRegs] [Proof.AesCbc.X86_64.sat]
    using Proof.AesCbc.X86_64.sat

/-- `sat` with 24 more bytes of stack, for the functions in a frame with a
record and a record in the function they call. -/
theorem sat56 (P : Spec.Cbc.aesSig.Post 64) :
    ∃ s, (Spec.Cbc.aesSig.contract abi (pre 64) P false (32 + 8 * 1 + 16) none).pre s := by
  implies_sat [Spec.Cbc.aesSig, pre, X86_64.abi, X86_64.argRegs] [Proof.AesCbc.X86_64.sat]
    using Proof.AesCbc.X86_64.sat

/-- `sat` with 16 more bytes of stack, for the functions in a frame with a record. -/
theorem sat48 (P : Spec.Cbc.aesSig.Post 64) :
    ∃ s, (Spec.Cbc.aesSig.contract abi (pre 64) P false 48 none).pre s := by
  implies_sat [Spec.Cbc.aesSig, pre, X86_64.abi, X86_64.argRegs] [Proof.AesCbc.X86_64.sat]
    using Proof.AesCbc.X86_64.sat

theorem args_length : ∀ s vals,
    abi.args ((Spec.Cbc.aesSig.words abi.ptrBits).map (·.bits abi.ptrBits)) = some vals →
      (vals s).length = (Spec.Cbc.aesSig.words abi.ptrBits).length := by
  intro s vals hv
  obtain rfl := Option.some.inj (hv.symm.trans (rfl : abi.args _ = some (regArgs Spec.Cbc.aesSig)))
  exact regArgs_length Spec.Cbc.aesSig s (by decide)

/-- An implementation with 8 bytes of stack that writes nothing in
`scratch` from `w` on, wrapped to zero the rest. -/
theorem wiped_verified {P : Spec.Cbc.aesSig.Post 64} {w : Nat} {name : String} {body : Prog isa}
    (z : ZeroizeImpl)
    (h : Verified target body (Spec.Cbc.aesSig.contract abi (pre 64) (tailPost 64 w P) false 8 none))
    (hsp : body.all (fun i => !isa.writesSp i) = true) (hd : body.x86_64Depth ≤ 8) (hw : w ≤ 2176)
    (hpost : ∀ vs m₁ m₂ m' x, vs.length = (Spec.Cbc.aesSig.words 64).length →
      (∀ b ∈ Sig.bufs Spec.Cbc.aesSig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (Spec.Cbc.aesSig.words 64) P vs m₁ m' x → Curry.apply (Spec.Cbc.aesSig.words 64) P vs m₂ m' x)
    (hout : ∀ vs m m₁ m₂ x, vs.length = (Spec.Cbc.aesSig.words 64).length →
      (Sig.bufs Spec.Cbc.aesSig.params vs).Pairwise (fun a b => (a.2 || b.2) → a.1.Disjoint b.1) →
      (∀ b ∈ Sig.bufs Spec.Cbc.aesSig.params vs, b.1.Disjoint ⟨vs.getD 5 0, 272 * Elem.u64.size⟩ →
        ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (Spec.Cbc.aesSig.words 64) P vs m m₁ x → Curry.apply (Spec.Cbc.aesSig.words 64) P vs m m₂ x) :
    Verified target (wiped z w name body)
      (Spec.Cbc.aesSig.contract abi (pre 64) (wipedPost 64 P fun i => decide (i < w)) false 32 none) :=
  Verified.callWipeTail' (ps₁ := [("schedule", .array false .u8 240), ("rounds", .int .usize true),
      ("iv", .array true .u8 16), ("data", .slice true (.array .u8 16) "n")]) (ps₂ := [])
    (nm := "scratch") (e := .u64) (k := 272) (i := 5) h z.verified (by decide) rfl rfl rfl
    (by simp only [Elem.size]; omega_using [hw]) (by omega_using [hw]) (by decide) hsp hd z.spSafe z.noMx (by rw [z.xd])
    (Nat.zero_le _) (pre_local 64) (tailPost_local 64 w P hpost) (tailPost_out 64 w P hout hw)
    (wipedTail 64 w P) (sat _)

/-! ## The implementations, wrapped -/

theorem decrypt_depth (v : BlocksImpl) : (Caller.decrypt v).x86_64Depth ≤ 8 := by
  unfold Caller.decrypt
  split
  · decide
  · split
    · decide
    · simp only [Impl.AesCbc.X86_64.decrypt, Impl.AesCbc.X86_64.batched, Impl.AesCbc.X86_64.groups,
        Impl.AesCbc.X86_64.decGroup, Impl.AesCbc.X86_64.decBody, Code.x86_64Depth, v.decNoStack, Nat.max_le]
      omega_using []

theorem encrypt_depth (v : BlocksImpl) : (Caller.encrypt v).x86_64Depth ≤ 8 := by
  unfold Caller.encrypt
  split
  · decide
  · simp only [Impl.AesCbc.X86_64.encrypt, Impl.AesCbc.X86_64.whole, Impl.AesCbc.X86_64.encBody,
      Code.x86_64Depth, v.encNoStack, Nat.max_le]
    omega_using []

/-- The bytes of `scratch` that `Caller.decrypt v` may write: 224 for the
loops in AES-NI or VAES registers, all of them for the others. -/
def decWrites (v : BlocksImpl) : Nat :=
  if Caller.vaes v then 224 else if Caller.hardware v then 224 else 2176

theorem decWrites_le (v : BlocksImpl) : decWrites v ≤ 2176 := by
  unfold decWrites; split
  · decide
  · split <;> decide

/-- `Caller.decrypt v` writes nothing in `scratch` from `decWrites v` on. -/
theorem decrypt_tail (v : BlocksImpl) :
    Verified target (Caller.decrypt v)
      (Spec.Cbc.aesSig.contract abi (pre 64) (tailPost 64 (decWrites v) (decPost 64)) false 8 none) := by
  have h : Verified target (Caller.decrypt v)
      (Spec.Cbc.aesSig.contract abi (pre 64) (decPost 64) false 8 none) :=
    Proof.AesCbc.decrypt_keyed (Caller.decryptVerified v)
  unfold decWrites
  split
  · rename_i hv
    exact Verified.cbc_tail_of_written h (fun s t s' hs he => by
      have hw := Caller.decWritten_ok v s t s' hs he
      rwa [Caller.decWritten, ite_eq_left hv] at hw) args_length
  · rename_i hv
    split
    · rename_i hh
      exact Verified.cbc_tail_of_written h (fun s t s' hs he => by
        have hw := Caller.decWritten_ok v s t s' hs he
        rwa [Caller.decWritten, ite_eq_right hv, ite_eq_left hh] at hw) args_length
    · exact Verified.cbc_tail_full h

/-- `vg_aes_cbc_decrypt` for `v`, wrapped with `z`. -/
def decrypt (v : BlocksImpl) (z : ZeroizeImpl) : Prog isa :=
  wiped z (decWrites v) ("vg_aes_cbc_decrypt_unwiped" ++ v.suffix) (Caller.decrypt v)

theorem decrypt_verified (v : BlocksImpl) (z : ZeroizeImpl) :
    Verified target (decrypt v z) (wipedContract decPost (fun i => decide (i < decWrites v)) abi 32) :=
  wiped_verified z (decrypt_tail v) (Caller.decryptSpSafe v) (decrypt_depth v) (decWrites_le v)
    (decPost_local 64) (decPost_out 64)

theorem decrypt_spSafe (v : BlocksImpl) (z : ZeroizeImpl) :
    (decrypt v z).all (fun i => !isa.writesSp i) = true :=
  wiped_spSafe (Caller.decryptSpSafe v)

/-- `vg_aes_cbc_encrypt` for `v`, wrapped with `z`: for the baseline loop,
which may write all of `scratch`. -/
def encrypt (v : BlocksImpl) (z : ZeroizeImpl) : Prog isa :=
  wiped z 2176 ("vg_aes_cbc_encrypt_unwiped" ++ v.suffix) (Caller.encrypt v)

theorem encrypt_verified (v : BlocksImpl) (z : ZeroizeImpl) :
    Verified target (encrypt v z) (wipedContract encPost (fun i => decide (i < 2176)) abi 32) :=
  wiped_verified z (Verified.cbc_tail_full (Proof.AesCbc.encrypt_keyed (Caller.verified v)))
    (Caller.spSafe v) (encrypt_depth v) (by decide) (encPost_local 64) (encPost_out 64)

theorem encrypt_spSafe (v : BlocksImpl) (z : ZeroizeImpl) :
    (encrypt v z).all (fun i => !isa.writesSp i) = true :=
  wiped_spSafe (Caller.spSafe v)

/-- The loop in AES-NI registers that encrypts writes nothing in `scratch`,
and uses no stack. -/
theorem encrypt_free (v : BlocksImpl) (h : Caller.hardware v = true) :
    Verified target (Caller.encrypt v) (wipedContract encPost (fun _ => false) abi 0) :=
  Verified.cbc_of_unwritten (Proof.AesCbc.encrypt_keyed (Caller.verifiedFree v h))
    (Caller.writtenFree v h) args_length

/-- `vg_aes_cbc_decrypt_vaes_avx512`, wrapped. -/
def decryptVaes512 : Prog isa :=
  wiped .avx 224 "vg_aes_cbc_decrypt_unwiped_vaes_avx512" Impl.AesCbc.X86_64.Vaes512Decrypt.decrypt

theorem decryptVaes512_verified :
    Verified target decryptVaes512 (wipedContract decPost (fun i => decide (i < 224)) abi 32) :=
  wiped_verified .avx (Verified.cbc_tail_of_written (Proof.AesCbc.decrypt_keyed Vaes512Decrypt.verified)
      Vaes512Decrypt.written args_length)
    Vaes512Decrypt.spSafe (by decide) (by decide) (decPost_local 64) (decPost_out 64)

theorem decryptVaes512_spSafe : decryptVaes512.all (fun i => !isa.writesSp i) = true :=
  wiped_spSafe Vaes512Decrypt.spSafe

/-! ## Without secret residue -/

/-- The postcondition of `vg_aes_cbc_encrypt` reads the memory on return only
within the buffers. -/
theorem encryptOut (S : Nat → Bool) (stack : Nat) :
    Scrub.PostOut (wipedContract encPost S abi stack) (Spec.Cbc.aesSig.retBits 64) :=
  Scrub.postOut_of_local (leak := none) Scrub.ScrubAbi.plain (wipedPost_ret _ _ S (encPost_ret _))

/-- The postcondition of `vg_aes_cbc_decrypt` reads the memory on return only
within the buffers. -/
theorem decryptOut (S : Nat → Bool) (stack : Nat) :
    Scrub.PostOut (wipedContract decPost S abi stack) (Spec.Cbc.aesSig.retBits 64) :=
  Scrub.postOut_of_local (leak := none) Scrub.ScrubAbi.plain (wipedPost_ret _ _ S (decPost_ret _))

theorem encrypt_eq_fn (v : BlocksImpl) (z : ZeroizeImpl) (lv : Impl.Scrub.X86_64.VecLevel) :
    Impl.AesCbc.X86_64.Fn.encrypt.body lv (Caller.hardware v) v.enc v.suffix z.name z.code =
      Impl.Scrub.X86_64.scrubAll lv 0 32 (encrypt v z) := rfl

theorem decrypt_eq_fn (v : BlocksImpl) (z : ZeroizeImpl) (lv : Impl.Scrub.X86_64.VecLevel) :
    Impl.AesCbc.X86_64.Fn.decrypt.body lv (Caller.vaes v) (Caller.hardware v) v.dec v.suffix z.name z.code =
      Impl.Scrub.X86_64.scrubAll lv 0 32 (decrypt v z) := rfl

/-- `vg_aes_cbc_encrypt` over `v` and `z`, as emitted (`Impl.AesCbc.X86_64.Fn.encrypt`), meets
its contract in constant time and returns without secret residue: its code
is its code over a stub, with `v`'s and `z`'s where it calls them (`Fill`). -/
theorem encrypt_wipes.body (v : BlocksImpl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.AesCbc.X86_64.Fn.encrypt.body (v.level.join z.level) (Caller.hardware v) v.enc v.suffix z.name z.code)
      (wipedContract encPost (fun i => decide (i < 2176)) abi 32) 0 := by
  have := calleeSide_mono (level_join_left v.level z.level) (Nat.le_refl _) v.encSide
  have := calleeSide_mono (level_join_right v.level z.level) (Nat.le_refl _) z.side
  rw [encrypt_eq_fn]
  exact verifiedScrubbedAllFill (api := wipedApi encPost (fun i => decide (i < 2176))) (ks := 0) (n := fun _ => 0)
    (a := Impl.CallWipe.X86_64.callWipe .r9 2176 "" (Impl.AesCbc.X86_64.Fn.encBody (Caller.hardware v) ⟨"", .block []⟩) "" (.block []))
    { code := encrypt v z, stack := 32, verified := encrypt_verified v z, spSafe := encrypt_spSafe v z }
    _ (encryptOut _ _) (by unfold encrypt wiped Caller.encrypt; fill_calls) (Nat.zero_le _) (Nat.le_refl _)
    (ha := by cases Caller.hardware v <;> lit_decide)

/-- `encrypt_wipes.body` in a frame with a record, with a record in the
function it calls that calls others (`recordCalls`). -/
theorem encrypt_wipes (v : BlocksImpl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.AesCbc.X86_64.Fn.encrypt (v.level.join z.level) (Caller.hardware v) v.enc v.suffix z.name z.code)
      (wipedContract encPost (fun i => decide (i < 2176)) abi (32 + 8 * 1 + 16)) 0 := by
  have := calleeSide_mono (level_join_left v.level z.level) (Nat.le_refl _) v.encSide
  have := calleeSide_mono (level_join_right v.level z.level) (Nat.le_refl _) z.side
  have hfl : Fill (v.level.join z.level).level (fun _ => 0)
      (Impl.CallWipe.X86_64.callWipe .r9 2176 "" (Impl.AesCbc.X86_64.Fn.encBody (Caller.hardware v) ⟨"", .block []⟩) "" (.block []))
      (encrypt v z) := by unfold encrypt wiped Caller.encrypt; fill_calls
  have hst : stubSide (Impl.CallWipe.X86_64.callWipe .r9 2176 "" (Impl.AesCbc.X86_64.Fn.encBody (Caller.hardware v) ⟨"", .block []⟩) "" (.block []))
      0 (fun _ => 0) 32 [] = true := by cases Caller.hardware v <;> lit_decide
  have hf := fill_facts hfl hst
  exact framedRec_scrubKs (Kf := fun n => wipedContract encPost (fun i => decide (i < 2176)) abi n)
    (c := encrypt v z) (n := 32) 1 [] (Proof.Modes.cbcEncrypt_local _ _) (encrypt_wipes.body v z) (encrypt_spSafe v z)
    hf.1 (Nat.le_refl _) hf.2 (fill_fp hfl hst) (sat56 _)

theorem encrypt_scrubbedFn (v : BlocksImpl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.AesCbc.X86_64.Fn.encrypt (v.level.join z.level) (Caller.hardware v) v.enc v.suffix z.name z.code)
      (Spec.Cbc.aesEncryptApi.contract abi (32 + 8 * 1 + 16)) 0 :=
  encrypt_imp (encrypt_wipes v z) id

theorem encrypt_public (v : BlocksImpl) (z : ZeroizeImpl) :
    Spec.Cbc.aesScratchOut.Of abi
      (Impl.AesCbc.X86_64.Fn.encrypt (v.level.join z.level) (Caller.hardware v) v.enc v.suffix z.name z.code)
      (Spec.Cbc.aesEncryptApi.contract abi (32 + 8 * 1 + 16)) :=
  scratch_public (encrypt_wipes v z)

/-- The level of `vg_aes_cbc_decrypt`'s cleanup over `v` and `z`. -/
abbrev decLv (v : BlocksImpl) (z : ZeroizeImpl) : Impl.Scrub.X86_64.VecLevel :=
  (v.level.join z.level).join (Impl.AesCbc.X86_64.Fn.decLevel (Caller.vaes v))

/-- `vg_aes_cbc_decrypt` over `v` and `z`, as emitted (`Impl.AesCbc.X86_64.Fn.decrypt`). -/
theorem decrypt_wipes.body (v : BlocksImpl) (z : ZeroizeImpl) :
    VerifiedScrubbed target
      (Impl.AesCbc.X86_64.Fn.decrypt.body (decLv v z) (Caller.vaes v) (Caller.hardware v) v.dec v.suffix z.name z.code)
      (wipedContract decPost (fun i => decide (i < decWrites v)) abi 32) 0 := by
  rw [decrypt_eq_fn]
  unfold decLv
  cases hv : Caller.vaes v
  ·
    have hk := level_join_left (v.level.join z.level) (Impl.AesCbc.X86_64.Fn.decLevel false)
    have := calleeSide_mono (Nat.le_trans (level_join_left v.level z.level) hk) (Nat.le_refl _) v.decSide
    have := calleeSide_mono (Nat.le_trans (level_join_right v.level z.level) hk) (Nat.le_refl _) z.side
    have hs := level_join_right (v.level.join z.level) (Impl.AesCbc.X86_64.Fn.decLevel false)
    exact verifiedScrubbedAllFill (api := wipedApi decPost (fun i => decide (i < decWrites v))) (ks := 0) (n := fun _ => 0)
      (a := Impl.CallWipe.X86_64.callWipe .r9 (Impl.AesCbc.X86_64.Fn.decWrites (Caller.vaes v) (Caller.hardware v)) ""
        (Impl.AesCbc.X86_64.Fn.decBody (Caller.vaes v) (Caller.hardware v) ⟨"", .block []⟩) "" (.block []))
      { code := decrypt v z, stack := 32, verified := decrypt_verified v z, spSafe := decrypt_spSafe v z }
      _ (decryptOut _ _) (by unfold decrypt wiped Caller.decrypt decWrites; fill_calls)
      (Nat.zero_le _) (Nat.le_refl _) (ha := by rw [hv]; cases Caller.hardware v <;> lit_decide)
  ·
    have hk := level_join_left (v.level.join z.level) (Impl.AesCbc.X86_64.Fn.decLevel true)
    have := calleeSide_mono (Nat.le_trans (level_join_left v.level z.level) hk) (Nat.le_refl _) v.decSide
    have := calleeSide_mono (Nat.le_trans (level_join_right v.level z.level) hk) (Nat.le_refl _) z.side
    have hs := level_join_right (v.level.join z.level) (Impl.AesCbc.X86_64.Fn.decLevel true)
    exact verifiedScrubbedAllFill (api := wipedApi decPost (fun i => decide (i < decWrites v))) (ks := 1) (n := fun _ => 0)
      (a := Impl.CallWipe.X86_64.callWipe .r9 (Impl.AesCbc.X86_64.Fn.decWrites (Caller.vaes v) (Caller.hardware v)) ""
        (Impl.AesCbc.X86_64.Fn.decBody (Caller.vaes v) (Caller.hardware v) ⟨"", .block []⟩) "" (.block []))
      { code := decrypt v z, stack := 32, verified := decrypt_verified v z, spSafe := decrypt_spSafe v z }
      _ (decryptOut _ _) (by unfold decrypt wiped Caller.decrypt decWrites; fill_calls)
      hs (Nat.le_refl _) (ha := by rw [hv]; cases Caller.hardware v <;> lit_decide)

/-- `decrypt_wipes.body` in a frame with a record, with a record in the
function it calls that calls others (`recordCalls`). -/
theorem decrypt_wipes (v : BlocksImpl) (z : ZeroizeImpl) :
    VerifiedScrubbed target
      (Impl.AesCbc.X86_64.Fn.decrypt (decLv v z) (Caller.vaes v) (Caller.hardware v) v.dec v.suffix z.name z.code)
      (wipedContract decPost (fun i => decide (i < decWrites v)) abi (32 + 8 * 1 + 16)) 0 := by
  have hf : (decrypt v z).x86_64Depth ≤ 32 ∧ (UpperLock.inames (decrypt v z)).isEmpty = true ∧ noFp (decrypt v z) = true := by
    cases hv : Caller.vaes v
    · have hk := level_join_left (v.level.join z.level) (Impl.AesCbc.X86_64.Fn.decLevel false)
      have := calleeSide_mono (Nat.le_trans (level_join_left v.level z.level) hk) (Nat.le_refl _) v.decSide
      have := calleeSide_mono (Nat.le_trans (level_join_right v.level z.level) hk) (Nat.le_refl _) z.side
      have hfl : Fill ((v.level.join z.level).join (Impl.AesCbc.X86_64.Fn.decLevel false)).level (fun _ => 0)
          (Impl.CallWipe.X86_64.callWipe .r9 (Impl.AesCbc.X86_64.Fn.decWrites (Caller.vaes v) (Caller.hardware v)) ""
            (Impl.AesCbc.X86_64.Fn.decBody (Caller.vaes v) (Caller.hardware v) ⟨"", .block []⟩) "" (.block []))
          (decrypt v z) := by unfold decrypt wiped Caller.decrypt decWrites; fill_calls
      have hst : stubSide (Impl.CallWipe.X86_64.callWipe .r9 (Impl.AesCbc.X86_64.Fn.decWrites (Caller.vaes v) (Caller.hardware v)) ""
            (Impl.AesCbc.X86_64.Fn.decBody (Caller.vaes v) (Caller.hardware v) ⟨"", .block []⟩) "" (.block []))
          0 (fun _ => 0) 32 [] = true := by rw [hv]; cases Caller.hardware v <;> lit_decide
      exact ⟨(fill_facts hfl hst).1, (fill_facts hfl hst).2, fill_fp hfl hst⟩
    · have hk := level_join_left (v.level.join z.level) (Impl.AesCbc.X86_64.Fn.decLevel true)
      have := calleeSide_mono (Nat.le_trans (level_join_left v.level z.level) hk) (Nat.le_refl _) v.decSide
      have := calleeSide_mono (Nat.le_trans (level_join_right v.level z.level) hk) (Nat.le_refl _) z.side
      have hfl : Fill ((v.level.join z.level).join (Impl.AesCbc.X86_64.Fn.decLevel true)).level (fun _ => 0)
          (Impl.CallWipe.X86_64.callWipe .r9 (Impl.AesCbc.X86_64.Fn.decWrites (Caller.vaes v) (Caller.hardware v)) ""
            (Impl.AesCbc.X86_64.Fn.decBody (Caller.vaes v) (Caller.hardware v) ⟨"", .block []⟩) "" (.block []))
          (decrypt v z) := by unfold decrypt wiped Caller.decrypt decWrites; fill_calls
      have hst : stubSide (Impl.CallWipe.X86_64.callWipe .r9 (Impl.AesCbc.X86_64.Fn.decWrites (Caller.vaes v) (Caller.hardware v)) ""
            (Impl.AesCbc.X86_64.Fn.decBody (Caller.vaes v) (Caller.hardware v) ⟨"", .block []⟩) "" (.block []))
          1 (fun _ => 0) 32 [] = true := by rw [hv]; cases Caller.hardware v <;> lit_decide
      exact ⟨(fill_facts hfl hst).1, (fill_facts hfl hst).2, fill_fp hfl hst (level_join_right (v.level.join z.level) (Impl.AesCbc.X86_64.Fn.decLevel true))⟩
  exact framedRec_scrubKs (Kf := fun n => wipedContract decPost (fun i => decide (i < decWrites v)) abi n)
    (c := decrypt v z) (n := 32) 1 [] (Proof.Modes.cbcDecrypt_local _ _) (decrypt_wipes.body v z) (decrypt_spSafe v z)
    hf.1 (Nat.le_refl _) hf.2.1 hf.2.2 (sat56 _)

theorem decrypt_scrubbedFn (v : BlocksImpl) (z : ZeroizeImpl) :
    VerifiedScrubbed target
      (Impl.AesCbc.X86_64.Fn.decrypt (decLv v z) (Caller.vaes v) (Caller.hardware v) v.dec v.suffix z.name z.code)
      (Spec.Cbc.aesDecryptApi.contract abi (32 + 8 * 1 + 16)) 0 :=
  decrypt_imp (decrypt_wipes v z) id

theorem decrypt_public (v : BlocksImpl) (z : ZeroizeImpl) :
    Spec.Cbc.aesScratchOut.Of abi
      (Impl.AesCbc.X86_64.Fn.decrypt (decLv v z) (Caller.vaes v) (Caller.hardware v) v.dec v.suffix z.name z.code)
      (Spec.Cbc.aesDecryptApi.contract abi (32 + 8 * 1 + 16)) :=
  scratch_public (decrypt_wipes v z)

/-- `vg_aes_cbc_encrypt` as the loop in AES-NI registers alone, as emitted
(`Impl.AesCbc.X86_64.Fn.encryptFree`). -/
theorem encryptFree_wipes (v : BlocksImpl) (h : Caller.hardware v = true) :
    VerifiedScrubbed target (Impl.AesCbc.X86_64.Fn.encryptFree .sse) (wipedContract encPost (fun _ => false) abi 0) 0 := by
  have hc : Caller.encrypt v = Impl.AesCbc.X86_64.Encrypt.encrypt := by unfold Caller.encrypt; rw [ite_eq_left h]
  have hv := encrypt_free v h
  rw [hc] at hv
  exact verifiedScrubbedAll (api := wipedApi encPost (fun _ => false))
    { code := Impl.AesCbc.X86_64.Encrypt.encrypt, verified := hv, spSafe := hc ▸ Caller.spSafe v }
    .sse (encryptOut _ _)

theorem encryptFree_scrubbed (v : BlocksImpl) (h : Caller.hardware v = true) :
    VerifiedScrubbed target (Impl.AesCbc.X86_64.Fn.encryptFree .sse) (Spec.Cbc.aesEncryptApi.contract abi 0) 0 :=
  encrypt_imp (encryptFree_wipes v h) id

theorem encryptFree_public (v : BlocksImpl) (h : Caller.hardware v = true) :
    Spec.Cbc.aesScratchOut.Of abi
      (Impl.AesCbc.X86_64.Fn.encryptFree .sse)
      (Spec.Cbc.aesEncryptApi.contract abi 0) :=
  scratch_public (encryptFree_wipes v h)

/-- `vg_aes_cbc_decrypt_vaes_avx512`, as emitted (`Impl.AesCbc.X86_64.Fn.decryptVaes512`). -/
theorem decryptVaes512_wipes.body :
    VerifiedScrubbed target (Impl.AesCbc.X86_64.Fn.decryptVaes512.body .avx ZeroizeImpl.avx.name ZeroizeImpl.avx.code)
      (wipedContract decPost (fun i => decide (i < 224)) abi 32) 0 :=
  verifiedScrubbedAll (api := wipedApi decPost (fun i => decide (i < 224)))
    { code := decryptVaes512, stack := 32, verified := decryptVaes512_verified, spSafe := decryptVaes512_spSafe }
    .avx (decryptOut _ _)

/-- `decryptVaes512_wipes.body` in a frame with a record. -/
theorem decryptVaes512_wipes :
    VerifiedScrubbed target (Impl.AesCbc.X86_64.Fn.decryptVaes512 .avx ZeroizeImpl.avx.name ZeroizeImpl.avx.code)
      (wipedContract decPost (fun i => decide (i < 224)) abi 48) 0 :=
  framed_scrubKs (c := decryptVaes512) (n := 32) decryptVaes512_wipes.body (decryptOut _ _) decryptVaes512_spSafe
    (by lit_decide) (Nat.le_refl _) (by lit_decide) (hsat := by exact sat48 _)

theorem decryptVaes512_scrubbedFn :
    VerifiedScrubbed target (Impl.AesCbc.X86_64.Fn.decryptVaes512 .avx ZeroizeImpl.avx.name ZeroizeImpl.avx.code)
      (Spec.Cbc.aesDecryptApi.contract abi 48) 0 :=
  decrypt_imp decryptVaes512_wipes id

theorem decryptVaes512_public :
    Spec.Cbc.aesScratchOut.Of abi
      (Impl.AesCbc.X86_64.Fn.decryptVaes512 .avx ZeroizeImpl.avx.name ZeroizeImpl.avx.code)
      (Spec.Cbc.aesDecryptApi.contract abi 48) :=
  scratch_public decryptVaes512_wipes

/-! The code as emitted keeps `rsp`: the artifacts' `spSafe`. -/

theorem encryptFree_spSafeFn :
    (Impl.AesCbc.X86_64.Fn.encryptFree .sse).all (fun i => !isa.writesSp i) = true :=
  scrubKs_spSafe (by sp_safe)

theorem encrypt_spSafeFn (v : BlocksImpl) (z : ZeroizeImpl) :
    (Impl.AesCbc.X86_64.Fn.encrypt (v.level.join z.level) (Caller.hardware v) v.enc v.suffix z.name z.code).all
      (fun i => !isa.writesSp i) = true :=
  Scrub.framedRec_spSafe (scrubKs_spSafe (encrypt_spSafe v z))

theorem decrypt_spSafeFn (v : BlocksImpl) (z : ZeroizeImpl) :
    (Impl.AesCbc.X86_64.Fn.decrypt (decLv v z) (Caller.vaes v) (Caller.hardware v) v.dec v.suffix z.name
      z.code).all (fun i => !isa.writesSp i) = true :=
  Scrub.framedRec_spSafe (scrubKs_spSafe (decrypt_spSafe v z))

end VG.Proof.AesCbc.X86_64.Wiped
