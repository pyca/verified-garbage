module

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Proof.Framework.X86.FramedScrub
public import VerifiedGarbage.Proof.Modes.Local
meta import VerifiedGarbage.Proof.Framework.X86.FramedScrub
public import VerifiedGarbage.Impl.AesOfb.X86
public import VerifiedGarbage.Impl.AesOfb.X86.Final
public import VerifiedGarbage.Impl.StackScratch.X86
public import VerifiedGarbage.Proof.Aes.X86.BlocksVariant
public import VerifiedGarbage.Proof.AesCbc.X86.Wiped
public import VerifiedGarbage.Proof.AesCfb.X86.Final
public import VerifiedGarbage.Proof.AesOfb.Final
public import VerifiedGarbage.Proof.AesOfb.Rounds
public import VerifiedGarbage.Proof.AesOfb.Spec
public import VerifiedGarbage.Proof.AesOfb.X86.Body
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Framework.Scratch
public import VerifiedGarbage.Proof.Framework.X86.ScrubCall
public import VerifiedGarbage.Proof.Framework.X86.ScrubProved
public import VerifiedGarbage.Spec.Ofb.Contract
public import VerifiedGarbage.Spec.Ofb.Final
import VerifiedGarbage.Proof.Aes.ScrubLocal
import VerifiedGarbage.Proof.Aes.X86.AesNi.Lit
import VerifiedGarbage.Proof.AesCbc.Spec
import VerifiedGarbage.Proof.AesCbc.X86.CT
import VerifiedGarbage.Proof.AesCbc.X86.Verified
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.Framework.X86.StackScratchWipe
meta import VerifiedGarbage.Impl.AesOfb.X86.Final
meta import VerifiedGarbage.Proof.Aes.ScrubLocal
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Proof.Framework.X86.Lit
meta import VerifiedGarbage.Proof.Framework.X86.ScrubCall
meta import VerifiedGarbage.Proof.Framework.X86.ScrubProved
meta import VerifiedGarbage.Spec.Ofb.Contract
meta import VerifiedGarbage.Spec.Ofb.Final

/-!
# AES-OFB on x86: `Verified`

Correctness and constant time (for any implementation `v` of the block
functions), from the loop AES-CBC's proofs share, a state satisfying the
precondition, and the shared contract of `Spec/Ofb/Contract.lean`, with 24
bytes of stack: each call of a block function pushes its five arguments and
the return address.

The whole-block code of `v` is `cryptCode v`: around its chain if it has one
(`Chain.of`), the loop that keeps the output block in a register and calls
nothing (`Impl.AesOfb.X86.cryptChain`, `Chained` in `Body.lean`), which needs
none of those 24 bytes; for any other implementation, `crypt` around its block
function. Both meet the same contract (`cryptCode_verified`).
-/

@[expose] public section

namespace VG.Proof.AesOfb.X86

open VG VG.X86 VG.Impl.AesOfb.X86
open VG.Impl.AesCbc.X86 (whole blkCall)
open VG.Proof.AesCbc.X86
open VG.Proof.Aes.X86 (BlocksImpl)
open VG.Impl.Aes.X86 (Chain)

theorem crypt_spSafe (v : BlocksImpl) : (crypt v.enc).all (fun i => !isa.writesSp i) = true := by
  simp only [crypt, whole, body, blkCall, Code.all, v.encSpSafe]
  decide +kernel

/-- The shared contract, from the code's own (`modeX86 ofbMode`). -/
theorem ofb_implies : (modeX86 ofbMode).Implies (Proof.AesOfb.roundsContract X86.abi 24) :=
    { pre := by sig_implies_pre [Proof.AesOfb.roundsContract, Spec.Ofb.aesSig, Spec.Cbc.aesSig, X86.abi, X86.argSlots,
        X86.argVal, X86.argBytes, modeX86]
      -- `ofbMode.chain` counts the blocks, which are `n`.
      post := by
        intro s s' _ h
        sig_post [Proof.AesOfb.roundsContract, Spec.Ofb.aesSig, Spec.Cbc.aesSig, X86.abi, X86.argSlots, X86.argVal,
          X86.argBytes, modeX86, ofbMode]
        sig_reduce [Proof.AesOfb.roundsContract, Spec.Ofb.aesSig, Spec.Cbc.aesSig, X86.abi, X86.argSlots, X86.argVal,
          X86.argBytes, modeX86, ofbMode] at h
        sig_simp [Proof.AesOfb.roundsContract, Spec.Ofb.aesSig, Spec.Cbc.aesSig, X86.abi, X86.argSlots, X86.argVal,
          X86.argBytes, modeX86, ofbMode] [] at h
        rwa [VG.Proof.AesCbc.length_blocksAt] at h
      pub := by sig_implies_pub [Proof.AesOfb.roundsContract, Spec.Ofb.aesSig, Spec.Cbc.aesSig, X86.abi, X86.argSlots,
        X86.argVal, X86.argBytes, modeX86]
      sat := by
        have a0 : arg sat 0 = 0x1000 := by decide
        have a1 : arg sat 1 = 10 := by decide
        have a2 : arg sat 2 = 0x2000 := by decide
        have a3 : arg sat 3 = 0x3000 := by decide
        have a4 : arg sat 4 = 0 := by decide
        have a5 : arg sat 5 = 0x4000 := by decide
        have e : argAddr sat 0 = 0x8004 := by decide
        have esp : sat.gpr .esp = 0x8000 := rfl
        sig_implies_sat [Proof.AesOfb.roundsContract, Spec.Ofb.aesSig, Spec.Cbc.aesSig, X86.abi, X86.argSlots,
          X86.argVal, X86.argBytes, modeX86] [a0, a1, a2, a3, a4, a5, e, esp] using sat }

/-! ## The code of each implementation -/

/-- The whole-block code for `v`: around its chain if it has one (`Chain.of`),
which keeps the output block in a register with no call; otherwise `crypt`
around its block function. -/
def cryptCode (v : BlocksImpl) : Prog isa :=
  Chain.choose v.enc.name cryptChain (crypt v.enc)

theorem cryptCode_some {v : BlocksImpl} {c : Chain} (h : Chain.of v.enc.name = some c) :
    cryptCode v = cryptChain c := Proof.Aes.X86.Chain.choose_some h _ _

theorem cryptCode_none {v : BlocksImpl} (h : Chain.of v.enc.name = none) : cryptCode v = crypt v.enc :=
  Proof.Aes.X86.Chain.choose_none h _ _

theorem cryptCode_cases (v : BlocksImpl) :
    (∃ c, Chain.of v.enc.name = some c ∧ cryptCode v = cryptChain c) ∨ cryptCode v = crypt v.enc :=
  Proof.Aes.X86.Chain.choose_cases _ _ _

/-- `cryptCode v` runs to the code's own contract. -/
theorem cryptCode_correct (v : BlocksImpl) (s : State) (hs : (modeX86 ofbMode).pre s) :
    ∃ t s', Exec isa (cryptCode v) s t s' ∧ abiPreserved s s' ∧ (modeX86 ofbMode).post s s' := by
  rcases cryptCode_cases v with ⟨c, h, e⟩ | e <;> rw [e]
  · exact Chained.correct h s hs
  · exact whole_wp (body_ok v) (body_fp v) hs

theorem cryptCode_ct (v : BlocksImpl) :
    ConstantTime isa (modeX86 ofbMode).pre (modeX86 ofbMode).pub (cryptCode v) := by
  rcases cryptCode_cases v with ⟨c, h, e⟩ | e <;> rw [e]
  · exact Chained.ct h
  · exact whole_ct (body_ok v) (body_ct v)

theorem cryptCode_verified (v : BlocksImpl) :
    Verified X86.target (cryptCode v) (Proof.AesOfb.roundsContract X86.abi 24) :=
  Verified.of_correct (cryptCode_correct v) (cryptCode_ct v) ofb_implies

theorem cryptCode_spSafe (v : BlocksImpl) : (cryptCode v).all (fun i => !isa.writesSp i) = true := by
  rcases cryptCode_cases v with ⟨c, h, e⟩ | e <;> rw [e]
  · exact Chained.spSafe h
  · exact crypt_spSafe v

/-- No instruction of `cryptCode v`, or of the block function it calls, writes `ebp`. -/
theorem cryptCode_fp (v : BlocksImpl) : noFp (cryptCode v) = true := by
  rcases cryptCode_cases v with ⟨c, h, e⟩ | e <;> rw [e]
  · exact Chained.fp h
  · exact Proof.AesCbc.X86.ends_fp (mid := .loop (body v.enc) .ne) (by simpa [noFp, Code.all] using body_fp v)
      (by decide)

end VG.Proof.AesOfb.X86

end

/-!
# AES-OFB of a message's last piece on x86 (32-bit)

`cryptFinal_framed`: `vg_aes_ofb_final` (`Impl/AesOfb/X86/Final.lean`), for any
implementation `v` of the block functions (`BlocksImpl`), meets
`Proof.AesOfb.finalRoundsContract`, from which the shared contract follows
(`Proof.AesOfb.final_keyed`).

Its code is AES-CFB's final function around a call of the whole-block
AES-OFB function, so its proof is AES-CFB's (`Proof/AesCfb/X86/Final.lean`),
for OFB as a `Mode` (`ofbMode`): `final_wp` runs it, for any mode, to what it
leaves before restoring the registers (`Done`); `final_ct` gives its
constant time. `ofbFinalX86` is AES-CFB's code contract with OFB's
postcondition, which `final_post` gives from `Done` by
`Proof.AesOfb.cryptFinal_of`.
-/

@[expose] public section

namespace VG.Proof.AesOfb.X86

open VG VG.X86
open VG.Spec.Aes (bytesAt)
open VG.Proof.AesCfb.X86 (finalX86 FPre Done fW fR fIv fD fL fN final_wp final_ct finalSat all_of_noSp
  framed_spSafe)
open VG.Proof.AesCbc.X86 (modeX86)
open VG.Proof.Aes.X86 (BlocksImpl)
open VG.Impl.AesOfb.X86
open VG.Impl.AesCfb.X86 (final finalTail wholeCall)

/-- The code's contract, with the arguments on the stack `(schedule, rounds,
iv, data, len, scratch, save)`: AES-CFB's final functions' (`finalX86`),
with the data and the block at `iv` as `Spec.Ofb.CryptFinal` says, by AES
with the key schedule it is given. -/
def ofbFinalX86 : Contract isa :=
  { finalX86 true 24 with
    post := fun s s' => Spec.Ofb.CryptFinal (ciphAt s.mem ((arg s 0).setWidth 64) (arg s 1).toNat) 16 s.mem
      s'.mem ((arg s 2).setWidth 64) ((arg s 3).setWidth 64) (arg s 4).toNat }

/-- The contract the frame needs: the shared one, with `save`, 16 bytes, as
a seventh argument, and 52 bytes of stack (the whole-block function's
arguments, its return address and its own 24 bytes). -/
abbrev finalScratchContract : Contract isa :=
  Sig.scratchContract X86.abi Spec.Ofb.aesFinalSig "save" .u64 2 (finalPre X86.abi.ptrBits)
    (finalPost X86.abi.ptrBits) false 52

theorem final_implies : ofbFinalX86.Implies finalScratchContract := by
  have a0 : arg finalSat 0 = 0x1000 := by decide
  have a1 : arg finalSat 1 = 10 := by decide
  have a2 : arg finalSat 2 = 0x2000 := by decide
  have a3 : arg finalSat 3 = 0x3000 := by decide
  have a4 : arg finalSat 4 = 0 := by decide
  have a5 : arg finalSat 5 = 0x4000 := by decide
  have a6 : arg finalSat 6 = 0x5000 := by decide
  have e : argAddr finalSat 0 = 0x8004 := by decide
  have esp : finalSat.gpr .esp = 0x8000 := rfl
  sig_implies [finalScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app,
    Spec.Ofb.aesFinalSig, finalPre, finalPost, X86.abi, X86.argSlots, X86.argVal,
    X86.argBytes, ofbFinalX86, finalX86] [a0, a1, a2, a3, a4, a5, a6, e, esp] using finalSat

/-- `Spec.Ofb.CryptFinal`, from what the function leaves. -/
theorem final_post {s₀ s₁ s' : State} (h : Done ofbMode 24 s₀ s₁) (hm : s'.mem = s₁.mem) :
    ofbFinalX86.post s₀ s' := by
  show Spec.Ofb.CryptFinal (ciphAt s₀.mem ((fW s₀).setWidth 64) (fR s₀)) 16 s₀.mem s'.mem
    ((fIv s₀).setWidth 64) ((fD s₀).setWidth 64) (fL s₀)
  have e := AesCbc.length_blocksAt s₀.mem ((fD s₀).setWidth 64) (fN s₀)
  have hb := h.blocks
  have ht := h.tail
  have hi := h.iv
  rw [ofbMode_out] at hb
  rw [ofbMode_chain, e] at ht hi
  exact cryptFinal_of (aesWith_length _ _) (by rw [hm]; exact hb) (fun q hq => by rw [hm]; exact ht q hq)
    (by rw [hm]; exact hi)

theorem final_correct (v : BlocksImpl) (hsp : NoSp (cryptCode v)) (hst : stackUse (cryptCode v) ≤ 24)
    (s : State) (hs : ofbFinalX86.pre s) :
    ∃ t s', Exec isa (cryptFinal (cryptCode v) v.enc v.suffix) s t s' ∧ abiPreserved s s' ∧
      ofbFinalX86.post s s' := by
  obtain ⟨t, s', he, hg, s₁, h₁, hm⟩ :=
    final_wp (M := ofbMode) (fun s hs => cryptCode_correct v s hs.1) hsp hst (cryptCode_fp v) v
      (FPre.of (enc := true) hs)
  exact ⟨t, s', he, hg, final_post h₁ hm⟩

/-! ## The code's properties -/

theorem crypt_noSp (v : BlocksImpl) : NoSp (crypt v.enc) :=
  NoSp.of_all (by
    simp only [crypt, Impl.AesCbc.X86.whole, body, Impl.AesCbc.X86.blkCall, Code.allInstrs,
      all_of_noSp v.encNosp]
    decide +kernel)

theorem crypt_stack (v : BlocksImpl) : stackUse (crypt v.enc) = 24 := by
  simp only [crypt, Impl.AesCbc.X86.whole, body, Impl.AesCbc.X86.blkCall, stackUse, v.encStack]
  decide

/-- The whole-block code of `v` writes `esp` only in its frames and calls. -/
theorem cryptCode_noSp (v : BlocksImpl) : NoSp (cryptCode v) := by
  rcases cryptCode_cases v with ⟨c, h, e⟩ | e <;> rw [e]
  · exact Chained.noSp h
  · exact crypt_noSp v

/-- It uses at most the 24 bytes of stack of a call of a block function:
around a chain, none. -/
theorem cryptCode_stack (v : BlocksImpl) : stackUse (cryptCode v) ≤ 24 := by
  rcases cryptCode_cases v with ⟨c, h, e⟩ | e <;> rw [e]
  · rw [Chained.stack h]; decide
  · exact Nat.le_of_eq (crypt_stack v)

theorem cryptFinal_noSp (v : BlocksImpl) :
    (cryptFinal (cryptCode v) v.enc v.suffix).allInstrs (fun i => !Taint.clobbers i .esp) = true := by
  simp only [cryptFinal, final, wholeCall, finalTail, Impl.AesCbc.X86.blkCall, Code.allInstrs,
    all_of_noSp (cryptCode_noSp v), all_of_noSp v.encNosp]
  decide +kernel

theorem cryptFinal_stack (v : BlocksImpl) : stackUse (cryptFinal (cryptCode v) v.enc v.suffix) ≤ 52 := by
  have h := cryptCode_stack v
  obtain e6 : frameBytes (Instr.push [Reg.edi, Reg.esi, Reg.ebx, Reg.edx, Reg.ecx, Reg.eax]) = 24 := by decide
  obtain e5 : frameBytes (Instr.push [Reg.edx, Reg.edi, Reg.ebx, Reg.ecx, Reg.eax]) = 20 := by decide
  simp only [cryptFinal, final, wholeCall, finalTail, Impl.AesCbc.X86.blkCall, stackUse, v.encStack, Nat.max_le,
    e6, e5]
  omega_using [h]

theorem cryptFinal_spSafe (v : BlocksImpl) :
    (cryptFinal (cryptCode v) v.enc v.suffix).all (fun i => !isa.writesSp i) = true := by
  simp only [cryptFinal, final, wholeCall, finalTail, Impl.AesCbc.X86.blkCall, Code.all, cryptCode_spSafe v,
    v.encSpSafe]
  decide +kernel

/-! ## Verified -/

theorem cryptFinal_verified (v : BlocksImpl) :
    Verified X86.target (cryptFinal (cryptCode v) v.enc v.suffix) finalScratchContract :=
  Verified.of_correct (final_correct v (cryptCode_noSp v) (cryptCode_stack v))
    (final_ct (enc := true) (fun s hs => cryptCode_correct v s hs.1)
      (fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ => cryptCode_ct v s₁ s₂ t₁ t₂ s₁' s₂' h₁.1 h₂.1) (cryptCode_noSp v)
      (cryptCode_stack v) v)
    final_implies

/-! ## With `save` on the stack

As AES-CFB's final functions, the code runs in a frame of 48 bytes
(`withStackScratchWiped 48 6 4`): the word standing for the return address,
a copy of the six arguments, `save`'s address, and `save`'s 16 bytes, which
it zeroes before returning. The code's calls use 52 bytes below it, so 100
in all. -/

theorem frameSat_pre : ∃ s, (Spec.Ofb.aesFinalSig.contract X86.abi (pre := finalPre X86.abi.ptrBits)
    (post := finalPost X86.abi.ptrBits) (stack := 100)).pre s := by
  have a0 : arg AesCbc.X86.sat 0 = 0x1000 := by decide
  have a1 : arg AesCbc.X86.sat 1 = 10 := by decide
  have a2 : arg AesCbc.X86.sat 2 = 0x2000 := by decide
  have a3 : arg AesCbc.X86.sat 3 = 0x3000 := by decide
  have a4 : arg AesCbc.X86.sat 4 = 0 := by decide
  have a5 : arg AesCbc.X86.sat 5 = 0x4000 := by decide
  have e : argAddr AesCbc.X86.sat 0 = 0x8004 := by decide
  have esp : AesCbc.X86.sat.gpr .esp = 0x8000 := rfl
  sig_implies_sat [Spec.Ofb.aesFinalSig, finalPre, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
    [a0, a1, a2, a3, a4, a5, e, esp] using AesCbc.X86.sat

theorem cryptFinal_framed (v : BlocksImpl) :
    Verified X86.target (Impl.StackScratch.X86.withStackScratchWiped 48 6 4 (cryptFinal (cryptCode v) v.enc v.suffix))
      (finalRoundsContract X86.abi 100) :=
  X86.Verified.stackScratchWiped (sig := Spec.Ofb.aesFinalSig) (nm := "save") (e := .u64) (n := 2)
    (pre := finalPre X86.abi.ptrBits) (post := finalPost X86.abi.ptrBits) (wa := false) (stack := 52)
    (bytes := 48) (words := 4) (cryptFinal_verified v) (by decide) (cryptFinal_noSp v) (cryptFinal_stack v)
    (by decide) (finalPre_local _) (finalPost_local _) (finalPost_localOut _) frameSat_pre

theorem cryptFinal_framed_spSafe (v : BlocksImpl) :
    (Impl.StackScratch.X86.withStackScratchWiped 48 6 4 (cryptFinal (cryptCode v) v.enc v.suffix)).all
      (fun i => !isa.writesSp i) = true :=
  framed_spSafe (cryptFinal_spSafe v)

end VG.Proof.AesOfb.X86

end

/-!
# AES-OFB on x86 (32-bit), without secret residue

`vg_aes_ofb` and `vg_aes_ofb_final` read the memory on return only within
the data and the IV (`ofbOut`, `ofbFinalOut`), as on PPC64LE
(`Proof/Aes/PPC64LE/Scrub.lean`): what the scrub of their frames and calls
needs (`X86.Scrub.PostOut`).

Each as emitted (`Impl.AesOfb.X86.Fn`) zeroes the stack of its contract
below `esp` and clears the registers, and returns without secret residue
(`X86.Scrub.verifiedScrubbedAll`: `ofb_scrubbed`, `ofbFinal_scrubbed`). What that needs of the code (`scrubFSide`) holds whatever the
implementation of the block function (`crypt_scrub`, `final_scrub`): from
OFB's code with a stub block function, whose code is `.block []`, which the
kernel evaluates once (`crypt_side`, `final_side`), the implementation's own
facts (`BlocksImpl.encScrub`, its stack), and `Fill`, which `fill_calls`
proves by walking only OFB's code. `vg_aes_ofb_final` calls `vg_aes_ofb`'s
code as `vg_aes_ofb_core` (`Impl.AesOfb.X86.cryptFinal`), unscrubbed. The
whole-block code around a chain (`cryptCode`) is a closed term, which the
kernel evaluates as it is (`chain_side`), and the final function around it
with the stub block function (`finalChain_side`).
-/

@[expose] public section

namespace VG.Proof.AesOfb.X86.Scrub

open VG.X86 VG.X86.Scrub VG.Proof.Aes.ScrubLocal

/-- A count of elements of `k` bytes, which the contract reads as its low 32
bits, spans at most the bytes of the buffer `Sig.bufs` gives it. -/
private theorem len_le (x : BitVec 64) (k : Nat) : ((ArgWord.int abi.ptrBits).ofRaw x).toNat * k ≤ x.toNat * k := by
  show (x.setWidth 32).toNat * k ≤ x.toNat * k
  rw [BitVec.toNat_setWidth]
  exact Nat.mul_le_mul_right _ (Nat.mod_le _ _)

private theorem len_le1 (x : BitVec 64) : ((ArgWord.int abi.ptrBits).ofRaw x).toNat ≤ x.toNat * Elem.u8.size := by
  have := len_le x 1
  rwa [Nat.mul_one] at this

theorem ofbOut (stack : Nat) :
    PostOut (Spec.Ofb.aesContract abi stack) (Spec.Ofb.aesSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sch, rd, iv, dt, ln, sc], _ =>
      simp only [Spec.Ofb.aesSig, Spec.Cbc.aesSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hb
      show ∀ key, Spec.Aes.KeySchedule m sch _ key → Spec.Cbc.blocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 16 = _
      intro key hk
      rw [blocksAt_of0 hb.2.2.1 (len_le ln 16), bytesAt_of0 (n := 16) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem ofbFinalOut (stack : Nat) :
    PostOut (Spec.Ofb.aesFinalContract abi stack) (Spec.Ofb.aesFinalSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sch, rd, iv, dt, ln, sc], _ =>
      simp only [Spec.Ofb.aesFinalSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hb
      show ∀ key, Spec.Aes.KeySchedule m sch _ key → Spec.Aes.bytesAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 16 = _
      intro key hk
      rw [bytesAt_of0 hb.2.2.1 (len_le1 ln), bytesAt_of0 (n := 16) hb.2.1 (Nat.le_refl _)]
      exact h key hk

/-! ## What the scrub needs of the code -/

open Impl.StackScratch.X86 (withStackScratchWiped)
open Proof.Aes.X86 (BlocksImpl)
open Impl.Aes.X86 (Chain)

/-- A block function with no code. -/
def stubBlocks : Impl.Aes.X86.Blocks := ⟨"", .block []⟩

-- OFB's own code, with the stub, as literals for the kernel's evaluation.
materialize_code cryptStub := Impl.AesOfb.X86.crypt stubBlocks
materialize_code finalStub :=
  withStackScratchWiped 48 6 4 (Impl.AesOfb.X86.cryptFinal (Impl.AesOfb.X86.crypt stubBlocks) stubBlocks "")
materialize_code finalAesNiStub := withStackScratchWiped 48 6 4
  (Impl.AesOfb.X86.cryptFinal (Impl.AesOfb.X86.cryptChain Chain.aesNi) stubBlocks "")
materialize_code finalSsse3Stub := withStackScratchWiped 48 6 4
  (Impl.AesOfb.X86.cryptFinal (Impl.AesOfb.X86.cryptChain Chain.ssse3) stubBlocks "")

theorem crypt_side : scrubFSide (Impl.AesOfb.X86.crypt stubBlocks) [] 24 = true := by
  lit_decide

theorem final_side : scrubFSide (withStackScratchWiped 48 6 4
    (Impl.AesOfb.X86.cryptFinal (Impl.AesOfb.X86.crypt stubBlocks) stubBlocks "")) [] 100 = true := by
  lit_decide

/-- Around a chain: the loop itself, which calls nothing. -/
theorem chain_side {name : String} {c : Chain} (h : Chain.of name = some c) :
    scrubFSide (Impl.AesOfb.X86.cryptChain c) [] 24 = true := by
  rcases Proof.Aes.X86.Chain.of_cases h with rfl | rfl <;> lit_decide

theorem finalChain_side {name : String} {c : Chain} (h : Chain.of name = some c) :
    scrubFSide (withStackScratchWiped 48 6 4
      (Impl.AesOfb.X86.cryptFinal (Impl.AesOfb.X86.cryptChain c) stubBlocks "")) [] 100 = true := by
  rcases Proof.Aes.X86.Chain.of_cases h with rfl | rfl <;> lit_decide

theorem crypt_fill (b : Impl.Aes.X86.Blocks) (hb : calleeSide b.code 0 = true) :
    Fill 0 (Impl.AesOfb.X86.crypt stubBlocks) (Impl.AesOfb.X86.crypt b) := by
  fill_calls

theorem final_fill (b : Impl.Aes.X86.Blocks) (sfx : String) (hb : calleeSide b.code 0 = true) :
    Fill 0 (withStackScratchWiped 48 6 4 (Impl.AesOfb.X86.cryptFinal (Impl.AesOfb.X86.crypt stubBlocks) stubBlocks ""))
      (withStackScratchWiped 48 6 4 (Impl.AesOfb.X86.cryptFinal (Impl.AesOfb.X86.crypt b) b sfx)) := by
  fill_calls

theorem finalChain_fill {name : String} {c : Chain} (h : Chain.of name = some c) (b : Impl.Aes.X86.Blocks) (sfx : String) (hb : calleeSide b.code 0 = true) :
    Fill 0 (withStackScratchWiped 48 6 4 (Impl.AesOfb.X86.cryptFinal (Impl.AesOfb.X86.cryptChain c) stubBlocks ""))
      (withStackScratchWiped 48 6 4 (Impl.AesOfb.X86.cryptFinal (Impl.AesOfb.X86.cryptChain c) b sfx)) := by
  rcases Proof.Aes.X86.Chain.of_cases h with rfl | rfl <;> fill_calls

/-- `scrubFSide` of `vg_aes_ofb`, whatever the implementation. -/
theorem crypt_scrub (v : BlocksImpl) : scrubFSide (cryptCode v) [] 24 = true := by
  cases h : Chain.of v.enc.name with
  | some c => rw [cryptCode_some h]; exact chain_side h
  | none =>
    rw [cryptCode_none h]
    exact scrubFSide_of_fill (crypt_fill _ (calleeSide_of_eq v.encStack v.encScrub)) crypt_side

/-- `scrubFSide` of `vg_aes_ofb_final`, whatever the implementation. -/
theorem final_scrub (v : BlocksImpl) :
    scrubFSide (withStackScratchWiped 48 6 4 (Impl.AesOfb.X86.cryptFinal (cryptCode v) v.enc v.suffix)) [] 100 =
      true := by
  cases h : Chain.of v.enc.name with
  | some c =>
    rw [cryptCode_some h]
    exact scrubFSide_of_fill (finalChain_fill h _ _ (calleeSide_of_eq v.encStack v.encScrub)) (finalChain_side h)
  | none =>
    rw [cryptCode_none h]
    exact scrubFSide_of_fill (final_fill _ _ (calleeSide_of_eq v.encStack v.encScrub)) final_side

/-! ## The functions as emitted -/

/-- `vg_aes_ofb` over `v` as emitted (`Impl.AesOfb.X86.Fn.crypt`)
meets its contract in constant time and returns without secret residue. -/
theorem ofb_scrubbed (v : BlocksImpl) :
    VerifiedScrubbed X86.target (Impl.AesOfb.X86.Fn.crypt (cryptCode v))
      (Spec.Ofb.aesContract X86.abi (24 + 32)) 0 :=
  framedOf (Modes.ofb_local X86.abi) (by x86_frame_sat)
    (hc := (Frameable.of_scrub (crypt_scrub v) (cryptCode_spSafe v)).scrubAll _) <|
    verifiedScrubbedAll (api := Spec.Ofb.aesApi) {
        suffix := v.suffix
        code := cryptCode v
        verified := Proof.AesOfb.keyed (cryptCode_verified v)
        spSafe := cryptCode_spSafe v }
      (ofbOut _) (W := 24) (hs := crypt_scrub v)

/-- `vg_aes_ofb_final` over `v` as emitted (`Impl.AesOfb.X86.Fn.cryptFinal`)
meets its contract in constant time and returns without secret residue. -/
theorem ofbFinal_scrubbed (v : BlocksImpl) :
    VerifiedScrubbed X86.target (Impl.AesOfb.X86.Fn.cryptFinal (cryptCode v) v.enc v.suffix)
      (Spec.Ofb.aesFinalContract X86.abi (100 + 32)) 0 :=
  framedOf (Modes.ofbFinal_local X86.abi) (by x86_frame_sat)
    (hc := (Frameable.of_scrub (final_scrub v) (cryptFinal_framed_spSafe v)).scrubAll _) <|
    verifiedScrubbedAll (api := Spec.Ofb.aesFinalApi) {
        suffix := v.suffix
        code := withStackScratchWiped 48 6 4 (Impl.AesOfb.X86.cryptFinal (cryptCode v) v.enc v.suffix)
        verified := Proof.AesOfb.final_keyed (cryptFinal_framed v)
        spSafe := cryptFinal_framed_spSafe v }
      (ofbFinalOut _) (W := 100) (hs := final_scrub v)

/-- `Impl.AesOfb.X86.Fn.crypt` writes `esp` only in its frames and calls. -/
theorem ofb_fnSpSafe (v : BlocksImpl) :
    (Impl.AesOfb.X86.Fn.crypt (cryptCode v)).all (fun i => !X86.isa.writesSp i) = true :=
  X86.Scrub.framed_spSafe <|
    scrubAll_spSafe (cryptCode_spSafe v)

/-- `Impl.AesOfb.X86.Fn.cryptFinal` writes `esp` only in its frames and calls. -/
theorem ofbFinal_fnSpSafe (v : BlocksImpl) :
    (Impl.AesOfb.X86.Fn.cryptFinal (cryptCode v) v.enc v.suffix).all (fun i => !X86.isa.writesSp i) = true :=
  X86.Scrub.framed_spSafe <|
    scrubAll_spSafe (cryptFinal_framed_spSafe v)

end VG.Proof.AesOfb.X86.Scrub
