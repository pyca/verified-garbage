module

public import VerifiedGarbage.Proof.Framework.X86.FramedScrub
public import VerifiedGarbage.Proof.Modes.Local
meta import VerifiedGarbage.Proof.Framework.X86.FramedScrub
public import VerifiedGarbage.Impl.AesEcb.X86
public import VerifiedGarbage.Proof.Aes.X86.BlocksVariant
public import VerifiedGarbage.Proof.AesEcb.Wipe
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Framework.X86.CallWipe
public import VerifiedGarbage.Proof.Framework.X86.InRecord
public import VerifiedGarbage.Proof.Framework.X86.ScrubCall
public import VerifiedGarbage.Proof.Framework.X86.ScrubProved
public import VerifiedGarbage.Proof.Zeroize.X86
public import VerifiedGarbage.Spec.AesEcb.Contract
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86.CallWith
import VerifiedGarbage.Proof.Framework.X86.Lit
meta import VerifiedGarbage.Impl.AesEcb.X86
meta import VerifiedGarbage.Proof.Aes.X86.BlocksVariant
meta import VerifiedGarbage.Proof.AesEcb.Wipe
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Proof.Framework.X86.CallWipe
meta import VerifiedGarbage.Proof.Framework.X86.CallWith
meta import VerifiedGarbage.Proof.Framework.X86.Lit
meta import VerifiedGarbage.Proof.Framework.X86.ScrubCall
meta import VerifiedGarbage.Proof.Framework.X86.ScrubProved
meta import VerifiedGarbage.Proof.Zeroize.X86
meta import VerifiedGarbage.Spec.AesEcb.Contract

/-!
# AES-ECB on x86

`vg_aes_ecb_encrypt` and `vg_aes_ecb_decrypt` (`Impl/AesEcb/X86.lean`), for
each implementation `v` of the blocks functions (`BlocksImpl`): where it
writes nothing in `scratch` (`v.encWritten = 0`), its code
(`encrypt_free`, `Verified.ecb_of_unwritten`); otherwise a call of it, then
of `vg_zeroize` on the first `v.encWritten` bytes of `scratch`, the only
ones it writes (`encrypt_verified`: `Verified.callWipeTail'`, with the side
conditions of `Proof/AesEcb/Wipe.lean`, with 32 bytes of stack, the frame
and the return address). Likewise for decryption. Which is emitted for
`v`, and its cleanup: `Proof/AesEcb/X86/Scrub.lean`.
-/

@[expose] public section

namespace VG.Proof.AesEcb.X86

open VG VG.X86 VG.Proof.Aes.X86

theorem zeroize_noSp : NoSp Impl.Zeroize.X86.zeroize := NoSp.of_all (by lit_decide)

theorem zeroize_stack : stackUse Impl.Zeroize.X86.zeroize ≤ 0 := by lit_decide

theorem enc_implies :
    (Proof.Aes.blocksX86 Spec.Aes.cipher).Implies (Proof.Aes.encryptBlocksRoundsContract X86.abi) := by
  have a0 : arg blocksSat 0 = 0x1000 := by decide
  have a1 : arg blocksSat 1 = 10 := by decide
  have a2 : arg blocksSat 2 = 0x3000 := by decide
  have a3 : arg blocksSat 3 = 0 := by decide
  have a4 : arg blocksSat 4 = 0x4000 := by decide
  have e : argAddr blocksSat 0 = 0x8004 := by decide
  have esp : blocksSat.gpr .esp = 0x8000 := rfl
  sig_implies [Proof.Aes.encryptBlocksRoundsContract, Spec.Aes.blocksSig, X86.abi, X86.argSlots,
    X86.argVal, X86.argBytes, Proof.Aes.blocksX86] [a0, a1, a2, a3, a4, e, esp] using blocksSat

theorem dec_implies :
    (Proof.Aes.blocksX86 Spec.Aes.invCipher).Implies (Proof.Aes.decryptBlocksRoundsContract X86.abi) := by
  have a0 : arg blocksSat 0 = 0x1000 := by decide
  have a1 : arg blocksSat 1 = 10 := by decide
  have a2 : arg blocksSat 2 = 0x3000 := by decide
  have a3 : arg blocksSat 3 = 0 := by decide
  have a4 : arg blocksSat 4 = 0x4000 := by decide
  have e : argAddr blocksSat 0 = 0x8004 := by decide
  have esp : blocksSat.gpr .esp = 0x8000 := rfl
  sig_implies [Proof.Aes.decryptBlocksRoundsContract, Spec.Aes.blocksSig, X86.abi, X86.argSlots,
    X86.argVal, X86.argBytes, Proof.Aes.blocksX86] [a0, a1, a2, a3, a4, e, esp] using blocksSat

theorem enc_verified (v : BlocksImpl) :
    Verified X86.target v.enc.code (Proof.Aes.encryptBlocksRoundsContract X86.abi) :=
  Verified.of_correct v.encOk v.encCt enc_implies

theorem dec_verified (v : BlocksImpl) :
    Verified X86.target v.dec.code (Proof.Aes.decryptBlocksRoundsContract X86.abi) :=
  Verified.of_correct v.decOk v.decCt dec_implies

theorem args_length : ∀ s vals,
    X86.abi.args ((Spec.Aes.blocksSig.words X86.abi.ptrBits).map (·.bits X86.abi.ptrBits)) = some vals →
      (vals s).length = (Spec.Aes.blocksSig.words X86.abi.ptrBits).length := by
  intro s vals hv
  obtain rfl := Option.some.inj (hv.symm.trans (rfl : X86.abi.args _ = some (stackArgs Spec.Aes.blocksSig)))
  exact stackArgs_length Spec.Aes.blocksSig s

/-- What a run writes of `scratch`, from the variant's bound. -/
theorem written_of {s s' : State} {w : Nat}
    (h : ∀ i, w ≤ i → i < 2048 →
      s'.mem ((arg s 4).setWidth 64 + BitVec.ofNat 64 i) = s.mem ((arg s 4).setWidth 64 + BitVec.ofNat 64 i)) :
    Sig.writtenWithin X86.abi Spec.Aes.blocksSig [("scratch", w)] s s' := by
  simp [Sig.writtenWithin, X86.abi, Spec.Aes.blocksSig, Sig.words, Param.words, ArgWord.bits, IntTy.bits,
    X86.argSlots, Sig.arrays, X86.argVal, Elem.size]
  exact h

theorem enc_written (v : BlocksImpl) : ∀ s t s',
    (Spec.Aes.blocksSig.contract X86.abi (pre 32) (post 32 enc) false 0 none).pre s →
      Exec isa v.enc.code s t s' → Sig.writtenWithin X86.abi Spec.Aes.blocksSig [("scratch", v.encWritten)] s s' :=
  fun s t s' hs he => written_of (v.encWrittenOk s (enc_implies.pre s hs) t s' he)

theorem dec_written (v : BlocksImpl) : ∀ s t s',
    (Spec.Aes.blocksSig.contract X86.abi (pre 32) (post 32 dec) false 0 none).pre s →
      Exec isa v.dec.code s t s' → Sig.writtenWithin X86.abi Spec.Aes.blocksSig [("scratch", v.decWritten)] s s' :=
  fun s t s' hs he => written_of (v.decWrittenOk s (dec_implies.pre s hs) t s' he)

/-- A state satisfying the ECB contracts' precondition. -/
theorem sat : ∃ s, (Spec.Aes.blocksSig.contract X86.abi (pre 32) (ecbPost 32 enc 2048) false 32).pre s := by
  have a0 : arg blocksSat 0 = 0x1000 := by decide
  have a1 : arg blocksSat 1 = 10 := by decide
  have a2 : arg blocksSat 2 = 0x3000 := by decide
  have a3 : arg blocksSat 3 = 0 := by decide
  have a4 : arg blocksSat 4 = 0x4000 := by decide
  have e : argAddr blocksSat 0 = 0x8004 := by decide
  have esp : blocksSat.gpr .esp = 0x8000 := rfl
  implies_sat [Spec.Aes.blocksSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes, pre]
    [a0, a1, a2, a3, a4, e, esp] using blocksSat

/-- The ECB contracts' precondition does not depend on the postcondition. -/
theorem sat' (post : Spec.Aes.blocksSig.Post 32) :
    ∃ s, (Spec.Aes.blocksSig.contract X86.abi (pre 32) post false 32).pre s := sat

/-- `vg_aes_ecb_encrypt` for `v`, where its blocks function writes nothing in
`scratch`: that function's code. -/
theorem encrypt_free (v : BlocksImpl) (h : v.encWritten = 0) :
    Verified X86.target v.enc.code (wipedContract enc 0 X86.abi 0) :=
  Verified.ecb_of_unwritten (Proof.Aes.encryptBlocks_keyed (enc_verified v)) (h ▸ enc_written v) args_length

/-- `vg_aes_ecb_decrypt` for `v`, where its blocks function writes nothing in
`scratch`. -/
theorem decrypt_free (v : BlocksImpl) (h : v.decWritten = 0) :
    Verified X86.target v.dec.code (wipedContract dec 0 X86.abi 0) :=
  Verified.ecb_of_unwritten (Proof.Aes.decryptBlocks_keyed (dec_verified v)) (h ▸ dec_written v) args_length

/-- `vg_aes_ecb_encrypt` for `v`: its blocks function, then the zeroize
function on the bytes of `scratch` it writes. -/
theorem encrypt_verified (v : BlocksImpl) :
    Verified X86.target (Impl.AesEcb.X86.wiped v.enc v.encWritten) (wipedContract enc v.encWritten X86.abi 32) :=
  Verified.callWipeTail' (sig := Spec.Aes.blocksSig) (stack := 0) (zst := 0)
    (pre := pre 32) (post := postTail 32 enc v.encWritten) (post' := ecbPost 32 enc v.encWritten)
    (ps₁ := [("schedule", .array false .u8 240), ("rounds", .int .usize true),
      ("data", .slice true (.array .u8 16) "n")]) (ps₂ := []) (i := 4) (j := 4)
    (Verified.tail_of_written (Proof.Aes.encryptBlocks_keyed (enc_verified v)) (enc_written v) args_length)
    Proof.Zeroize.X86.verified
    (by decide) rfl rfl (by decide) (Nat.le_trans v.encWrittenLe (by decide)) (by have := v.encWrittenLe; omega_using [this])
    (by decide) v.encNosp (by rw [v.encStack]) zeroize_noSp zeroize_stack (by decide)
    (pre_local 32) (postTail_local 32 _ _) (postTail_out 32 _ v.encWrittenLe) (wipedTail 32 _ _) (sat' _)

/-- `vg_aes_ecb_decrypt` for `v`. -/
theorem decrypt_verified (v : BlocksImpl) :
    Verified X86.target (Impl.AesEcb.X86.wiped v.dec v.decWritten) (wipedContract dec v.decWritten X86.abi 32) :=
  Verified.callWipeTail' (sig := Spec.Aes.blocksSig) (stack := 0) (zst := 0)
    (pre := pre 32) (post := postTail 32 dec v.decWritten) (post' := ecbPost 32 dec v.decWritten)
    (ps₁ := [("schedule", .array false .u8 240), ("rounds", .int .usize true),
      ("data", .slice true (.array .u8 16) "n")]) (ps₂ := []) (i := 4) (j := 4)
    (Verified.tail_of_written (Proof.Aes.decryptBlocks_keyed (dec_verified v)) (dec_written v) args_length)
    Proof.Zeroize.X86.verified
    (by decide) rfl rfl (by decide) (Nat.le_trans v.decWrittenLe (by decide)) (by have := v.decWrittenLe; omega_using [this])
    (by decide) v.decNosp (by rw [v.decStack]) zeroize_noSp zeroize_stack (by decide)
    (pre_local 32) (postTail_local 32 _ _) (postTail_out 32 _ v.decWrittenLe) (wipedTail 32 _ _) (sat' _)

theorem zeroize_spSafe : Impl.Zeroize.X86.zeroize.all (fun i => !isa.writesSp i) = true :=
  Code.all_of_spTest (by lit_decide)

/-- `wiped b` writes `esp` only in its frame and calls, if `b`'s code does
only in its frames. -/
theorem wiped_spSafe {b : Impl.Aes.X86.Blocks} {n : Nat} (h : b.code.all (fun i => !isa.writesSp i) = true) :
    (Impl.AesEcb.X86.wiped b n).all (fun i => !isa.writesSp i) = true := by
  have hz := zeroize_spSafe
  simp only [isa] at h hz
  simp only [Impl.AesEcb.X86.wiped, Impl.CallWipe.X86.callWipe, Code.all, isa, h, hz, Bool.true_and]
  simp [Impl.CallWipe.X86.zeroArgs, Instr.dst]
  decide

theorem encrypt_spSafe (v : BlocksImpl) :
    (Impl.AesEcb.X86.wiped v.enc v.encWritten).all (fun i => !isa.writesSp i) = true := wiped_spSafe v.encSpSafe

theorem decrypt_spSafe (v : BlocksImpl) :
    (Impl.AesEcb.X86.wiped v.dec v.decWritten).all (fun i => !isa.writesSp i) = true := wiped_spSafe v.decSpSafe

end VG.Proof.AesEcb.X86

end

/-!
# AES-ECB on x86 (32-bit), without secret residue

`vg_aes_ecb_encrypt` and `vg_aes_ecb_decrypt` read the memory on return only
within the data and `scratch` (`wipedOut`): what the scrub of their frames and
calls needs (`X86.Scrub.PostOut`).

Which code is emitted for an implementation `v` of the block functions
(`Impl.AesEcb.X86.Fn.crypt`), with its stack (`ecbStack`): where `v`'s
block function writes nothing in `scratch` and calls nothing (AES-NI's),
that function's code, then the clearing of the registers
(`X86.Scrub.verifiedScrubbed`), with none; otherwise the call of it, then
of `vg_zeroize` on the bytes of `scratch` it writes
(`Impl.AesEcb.X86.wiped`), which also zeroes its 32 bytes of stack
(`X86.Scrub.verifiedScrubbedAll`). `encrypt_wipes` and `decrypt_wipes`
prove each by cases, to leave the bytes of `scratch` that the block function
writes zero, and the others as they were: which implies its contract
(`encrypt_scrubbed`, `decrypt_scrubbed`) and that which bytes those are is public
(`encrypt_public`, `decrypt_public`). What that needs of the code (`scrubFSide`) holds
whatever the implementation (`wiped_scrub`): from the code with a stub,
whose block function's code and the instructions that pass `vg_zeroize`
its length, `zeroArgs`, are `.block []` (`wipedStub`), which the kernel
evaluates once, the implementation's own facts (`BlocksImpl.encScrub`, its
stack), and `Fill`, which `fill_calls` proves by walking only the call's
code.
-/

@[expose] public section

namespace VG.Proof.AesEcb.X86.Scrub

open VG.X86 VG.X86.Scrub
open Proof.Aes.X86 (BlocksImpl)
open Impl.CallWipe.X86 (frameSize copyArgs zeroArgs restoreRet)

/-! ## Postconditions -/

/-- The postcondition of `vg_aes_ecb_encrypt` and `vg_aes_ecb_decrypt` reads the
memory on return only within the buffers. -/
theorem wipedOut (g : List Byte → Spec.Aes.State → Spec.Aes.State) (w stack : Nat) :
    PostOut (wipedContract g w abi stack) (Spec.Aes.blocksSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain (ecbPost_out _ g w)

/-! ## What the scrub needs of the code -/

/-- `Impl.CallWipe.X86.callWipe 5 4 n` with a function of no code and no
name, and `.block []` where it passes `vg_zeroize` its length `n`. -/
def wipedStub : Prog isa :=
  .frame (.alloc (frameSize 5))
    (.seq (.block (copyArgs (frameSize 5) 5))
      (.seq (.call "" (.block []))
        (.seq (.block [])
          (.seq (.call "vg_zeroize" Impl.Zeroize.X86.zeroize) (.block (restoreRet 5))))))
    (.free (frameSize 5))

materialize_code wipedStubLit := wipedStub

theorem wiped_side : scrubFSide wipedStub [] 32 = true := by
  lit_decide

/-- The instructions that pass `vg_zeroize` its length, whatever it is. -/
theorem zeroArgs_side (n : Nat) : calleeSide (.block (zeroArgs 5 4 n)) 0 = true := rfl

theorem wiped_fill (b : Impl.Aes.X86.Blocks) (n : Nat) (hb : calleeSide b.code 0 = true)
    (hz : calleeSide (.block (zeroArgs 5 4 n)) 0 = true) :
    Fill 0 wipedStub (Impl.AesEcb.X86.wiped b n) := by
  fill_calls

/-- `scrubFSide` of the call of a block function `b`, then of `vg_zeroize`,
whatever `b`. -/
theorem wiped_scrub (b : Impl.Aes.X86.Blocks) (n : Nat) (hs : stackUse b.code = 0) (hc : calleeOk b.code = true) :
    scrubFSide (Impl.AesEcb.X86.wiped b n) [] 32 = true :=
  scrubFSide_of_fill (wiped_fill b n (calleeSide_of_eq hs hc) (zeroArgs_side n)) wiped_side

/-- `scrubSide` of a block function's code that calls nothing. -/
theorem free_scrub (b : Impl.Aes.X86.Blocks) (hn : b.code.noCalls = true) (hc : calleeOk b.code = true) :
    scrubSide b.code = true := by
  simp only [scrubSide, hn, hc, Bool.and_self]

/-! ## The functions as emitted -/

/-- Whether `vg_aes_ecb_encrypt` or `vg_aes_ecb_decrypt` over the block
function `b`, which writes the first `n` bytes of `scratch`, is `b`'s own
code (`Impl.AesEcb.X86.Fn.crypt`): where `b` writes nothing in `scratch`
and calls nothing. -/
def ecbFree (b : Impl.Aes.X86.Blocks) (n : Nat) : Bool := n == 0 && b.code.noCalls

/-- The stack of `vg_aes_ecb_encrypt` and `vg_aes_ecb_decrypt` over `b`:
none for `b`'s own code, 64 bytes for the call wiping `scratch` and its frame. -/
def ecbStack (b : Impl.Aes.X86.Blocks) (n : Nat) : Nat := if ecbFree b n then 0 else 64

theorem ecbFree_iff {b : Impl.Aes.X86.Blocks} {n : Nat} : ecbFree b n = true ↔ n = 0 ∧ b.code.noCalls = true := by
  simp only [ecbFree, Bool.and_eq_true, beq_iff_eq]

/-- `vg_aes_ecb_encrypt` over `v` as emitted (`Impl.AesEcb.X86.Fn.crypt`)
meets its contract in constant time and returns without secret residue. -/
theorem encrypt_wipes (v : BlocksImpl) :
    VerifiedScrubbed X86.target (Impl.AesEcb.X86.Fn.crypt (ecbFree v.enc v.encWritten) v.enc v.encWritten)
      (wipedContract enc v.encWritten X86.abi (ecbStack v.enc v.encWritten)) 0 := by
  unfold Impl.AesEcb.X86.Fn.crypt ecbStack
  by_cases hf : ecbFree v.enc v.encWritten = true
  · have h := ecbFree_iff.mp hf
    rw [ite_eq_left hf, ite_eq_left hf]
    exact h.1.symm ▸ verifiedScrubbed (api := wipedApi enc 0) {
      suffix := v.suffix
      code := v.enc.code
      verified := encrypt_free v h.1
      spSafe := v.encSpSafe } (free_scrub _ h.2 v.encScrub)
  · rw [ite_eq_right hf, ite_eq_right hf]
    exact framedOf (Modes.ecb_local enc _ X86.abi) (sat_args [0, 10] (by decide) (.inl rfl) (by decide +kernel))
      (hc := (Frameable.of_scrub (wiped_scrub _ _ v.encStack v.encScrub) (encrypt_spSafe v)).scrubAll _) <|
      verifiedScrubbedAll (api := wipedApi enc v.encWritten) {
          suffix := v.suffix
          code := Impl.AesEcb.X86.wiped v.enc v.encWritten
          stack := 32
          verified := encrypt_verified v
          spSafe := encrypt_spSafe v }
        (wipedOut enc _ _) (W := 32) (hs := wiped_scrub _ _ v.encStack v.encScrub)

theorem encrypt_scrubbed (v : BlocksImpl) :
    VerifiedScrubbed X86.target (Impl.AesEcb.X86.Fn.crypt (ecbFree v.enc v.encWritten) v.enc v.encWritten)
      (Spec.AesEcb.encryptContract X86.abi (ecbStack v.enc v.encWritten)) 0 :=
  encrypt_imp (encrypt_wipes v) id

/-- Where the function calls `b` it has a frame record, and `b`'s own code makes no call. -/
instance crypt_inRecord {b : Impl.Aes.X86.Blocks} {n : Nat} :
    InRecordCode (Impl.AesEcb.X86.Fn.crypt (ecbFree b n) b n) where
  ok := by
    unfold Impl.AesEcb.X86.Fn.crypt
    split
    · next h => exact InRecord.scrub (InRecord.of_noCalls (ecbFree_iff.mp h).2)
    · exact InRecord.framed

theorem encrypt_public (v : BlocksImpl) :
    Spec.AesEcb.scratchOut.Of X86.abi (Impl.AesEcb.X86.Fn.crypt (ecbFree v.enc v.encWritten) v.enc v.encWritten)
      (Spec.AesEcb.encryptContract X86.abi (ecbStack v.enc v.encWritten)) :=
  scratch_public (encrypt_wipes v)

/-- `vg_aes_ecb_decrypt` over `v` as emitted (`Impl.AesEcb.X86.Fn.crypt`)
meets its contract in constant time and returns without secret residue. -/
theorem decrypt_wipes (v : BlocksImpl) :
    VerifiedScrubbed X86.target (Impl.AesEcb.X86.Fn.crypt (ecbFree v.dec v.decWritten) v.dec v.decWritten)
      (wipedContract dec v.decWritten X86.abi (ecbStack v.dec v.decWritten)) 0 := by
  unfold Impl.AesEcb.X86.Fn.crypt ecbStack
  by_cases hf : ecbFree v.dec v.decWritten = true
  · have h := ecbFree_iff.mp hf
    rw [ite_eq_left hf, ite_eq_left hf]
    exact h.1.symm ▸ verifiedScrubbed (api := wipedApi dec 0) {
      suffix := v.suffix
      code := v.dec.code
      verified := decrypt_free v h.1
      spSafe := v.decSpSafe } (free_scrub _ h.2 v.decScrub)
  · rw [ite_eq_right hf, ite_eq_right hf]
    exact framedOf (Modes.ecb_local dec _ X86.abi) (sat_args [0, 10] (by decide) (.inl rfl) (by decide +kernel))
      (hc := (Frameable.of_scrub (wiped_scrub _ _ v.decStack v.decScrub) (decrypt_spSafe v)).scrubAll _) <|
      verifiedScrubbedAll (api := wipedApi dec v.decWritten) {
          suffix := v.suffix
          code := Impl.AesEcb.X86.wiped v.dec v.decWritten
          stack := 32
          verified := decrypt_verified v
          spSafe := decrypt_spSafe v }
        (wipedOut dec _ _) (W := 32) (hs := wiped_scrub _ _ v.decStack v.decScrub)

theorem decrypt_scrubbed (v : BlocksImpl) :
    VerifiedScrubbed X86.target (Impl.AesEcb.X86.Fn.crypt (ecbFree v.dec v.decWritten) v.dec v.decWritten)
      (Spec.AesEcb.decryptContract X86.abi (ecbStack v.dec v.decWritten)) 0 :=
  decrypt_imp (decrypt_wipes v) id

theorem decrypt_public (v : BlocksImpl) :
    Spec.AesEcb.scratchOut.Of X86.abi (Impl.AesEcb.X86.Fn.crypt (ecbFree v.dec v.decWritten) v.dec v.decWritten)
      (Spec.AesEcb.decryptContract X86.abi (ecbStack v.dec v.decWritten)) :=
  scratch_public (decrypt_wipes v)

/-- `Impl.AesEcb.X86.Fn.crypt` writes `esp` only in its frames and calls, if
the block function and the call wiping `scratch` do. -/
theorem crypt_fnSpSafe {free : Bool} {b : Impl.Aes.X86.Blocks} {n : Nat} (hb : b.code.all (fun i => !X86.isa.writesSp i) = true)
    (hw : (Impl.AesEcb.X86.wiped b n).all (fun i => !X86.isa.writesSp i) = true) :
    (Impl.AesEcb.X86.Fn.crypt free b n).all (fun i => !X86.isa.writesSp i) = true := by
  unfold Impl.AesEcb.X86.Fn.crypt
  split
  · exact scrub_spSafe hb
  · exact framed_spSafe (scrubAll_spSafe hw)

/-- `vg_aes_ecb_encrypt` over `v` as emitted writes `esp` only in its frames and calls. -/
theorem encrypt_fnSpSafe (v : BlocksImpl) :
    (Impl.AesEcb.X86.Fn.crypt (ecbFree v.enc v.encWritten) v.enc v.encWritten).all
      (fun i => !X86.isa.writesSp i) = true :=
  crypt_fnSpSafe v.encSpSafe (encrypt_spSafe v)

/-- `vg_aes_ecb_decrypt` over `v` as emitted writes `esp` only in its frames and calls. -/
theorem decrypt_fnSpSafe (v : BlocksImpl) :
    (Impl.AesEcb.X86.Fn.crypt (ecbFree v.dec v.decWritten) v.dec v.decWritten).all
      (fun i => !X86.isa.writesSp i) = true :=
  crypt_fnSpSafe v.decSpSafe (decrypt_spSafe v)

end VG.Proof.AesEcb.X86.Scrub
