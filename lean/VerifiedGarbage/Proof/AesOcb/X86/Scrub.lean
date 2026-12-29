module

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Proof.Framework.X86.FramedScrub
public import VerifiedGarbage.Proof.Modes.Local
meta import VerifiedGarbage.Proof.Framework.X86.FramedScrub
public import VerifiedGarbage.Proof.Framework.X86.ScrubCall
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.AesOcb.X86.Frame
public import VerifiedGarbage.Proof.CmacAes.Stream.X86.Frame
public import VerifiedGarbage.Spec.Ocb.Contract
public import VerifiedGarbage.Proof.Framework.X86.ScrubProved
public import VerifiedGarbage.Impl.AesOcb.X86
import VerifiedGarbage.Proof.AesOcb.Scratch
import VerifiedGarbage.Proof.Aes.ScrubLocal
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86.Lit
meta import VerifiedGarbage.Proof.Framework.X86.ScrubCall
meta import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Proof.AesOcb.X86.Frame
meta import VerifiedGarbage.Proof.CmacAes.Stream.X86.Frame
meta import VerifiedGarbage.Spec.Ocb.Contract
meta import VerifiedGarbage.Proof.AesOcb.Scratch
meta import VerifiedGarbage.Proof.Aes.ScrubLocal
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86.Lit
meta import VerifiedGarbage.Proof.Framework.X86.ScrubProved
meta import VerifiedGarbage.Impl.AesOcb.X86

/-!
# AES-OCB on x86 (32-bit), without secret residue

`vg_aes_ocb_init`, `vg_aes_ocb_seal` and `vg_aes_ocb_open` read the memory
on return only within the key context, the data and the tag (`initOut`,
`sealOut`, `openOut`), as on PPC64LE (`Proof/AesOcb/PPC64LE/Scrub.lean`):
what the scrub of their frames and calls needs (`X86.Scrub.PostOut`).
`init`'s does for a key of a length its precondition allows
(`postOut_of_local_pre`).

Each as emitted (`Impl.AesOcb.X86.Fn`) zeroes the stack of its contract
below `esp` (its frame of working space, `withStackScratch`, and its
callees') and clears the registers, and returns without secret residue
(`X86.Scrub.verifiedScrubbedAll`: `init_scrubbed`, `seal_scrubbed`,
`open_scrubbed`). What that needs of the code (`scrubFSide`) holds whatever the
implementation of the block functions (`init_scrub`, …): from OCB's code
with stub block functions, whose code is `.block []`, which the kernel
evaluates once (`init_side`, …), the implementation's own facts
(`BlocksImpl.encScrub`, …), and `Fill`, which `fill_calls` proves by walking
only OCB's code.
-/

@[expose] public section

namespace VG.Proof.AesOcb.X86.Scrub

open VG.X86 VG.X86.Scrub VG.Proof.Aes.ScrubLocal

/-- A length argument, which the contract reads as its low 32 bits, is at
most the bytes of the buffer `Sig.bufs` gives it. -/
private theorem len_le1 (x : BitVec 64) : (x.setWidth abi.ptrBits).toNat ≤ x.toNat * Elem.u8.size := by
  rw [BitVec.toNat_setWidth, show Elem.u8.size = 1 from rfl, Nat.mul_one]
  exact Nat.mod_le _ _

theorem initOut (stack : Nat) :
    PostOut (Spec.Ocb.initContract abi stack) (Spec.Ocb.initSig.retBits 32) :=
  postOut_of_local_pre (leak := none) ScrubAbi.plain (Proof.AesOcb.initPostOut_local _)

theorem sealOut (stack : Nat) :
    PostOut (Spec.Ocb.sealContract abi stack) (Spec.Ocb.sealSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [cp, rd, np, nl, ap, al, dp, dl, tp, tl], _ =>
      simp only [Spec.Ocb.sealSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hb
      change Curry.apply [ArgWord.addr, ArgWord.int abi.ptrBits, ArgWord.addr, ArgWord.int abi.ptrBits, ArgWord.addr,
        ArgWord.int abi.ptrBits, ArgWord.addr, ArgWord.int abi.ptrBits, ArgWord.addr, ArgWord.int abi.ptrBits]
        (Spec.Ocb.sealPost abi.ptrBits) _ m m₁ r at h
      change Curry.apply [ArgWord.addr, ArgWord.int abi.ptrBits, ArgWord.addr, ArgWord.int abi.ptrBits, ArgWord.addr,
        ArgWord.int abi.ptrBits, ArgWord.addr, ArgWord.int abi.ptrBits, ArgWord.addr, ArgWord.int abi.ptrBits]
        (Spec.Ocb.sealPost abi.ptrBits) _ m m₂ r
      dsimp only [Curry.apply, Spec.Ocb.sealPost, ArgWord.ofRaw] at h ⊢
      intro key hk
      rw [h key hk, bytesAt_of0 hb.2.2.2.1 (len_le1 dl), bytesAt_of0 hb.2.2.2.2 (len_le1 tl)]

theorem openOut (stack : Nat) :
    PostOut (Spec.Ocb.openContract abi stack) (Spec.Ocb.openSig.retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [cp, rd, np, nl, ap, al, dp, dl, tp, tl], _ =>
      simp only [Spec.Ocb.openSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hb
      change Curry.apply [ArgWord.addr, ArgWord.int abi.ptrBits, ArgWord.addr, ArgWord.int abi.ptrBits, ArgWord.addr,
        ArgWord.int abi.ptrBits, ArgWord.addr, ArgWord.int abi.ptrBits, ArgWord.addr, ArgWord.int abi.ptrBits]
        (Spec.Ocb.openPost abi.ptrBits) _ m m₁ r at h
      change Curry.apply [ArgWord.addr, ArgWord.int abi.ptrBits, ArgWord.addr, ArgWord.int abi.ptrBits, ArgWord.addr,
        ArgWord.int abi.ptrBits, ArgWord.addr, ArgWord.int abi.ptrBits, ArgWord.addr, ArgWord.int abi.ptrBits]
        (Spec.Ocb.openPost abi.ptrBits) _ m m₂ r
      dsimp only [Curry.apply, Spec.Ocb.openPost, ArgWord.ofRaw] at h ⊢
      intro key hk
      rw [bytesAt_of0 hb.2.2.2.1 (len_le1 dl)]
      exact h key hk

/-! ## What the scrub needs of the code -/

open Impl.StackScratch.X86 (withStackScratch)
open Proof.Aes.X86 (BlocksImpl)

/-- Block functions and key expansion with no code, by a name that does not
choose the whole blocks with AES-NI (`Impl.AesOcb.X86.hardware`). -/
def stubCallees : Impl.AesOcb.X86.Callees := ⟨⟨"", .block []⟩, ⟨"", .block []⟩, ⟨"", .block []⟩, ""⟩

/-- `stubCallees` by the name that chooses them. -/
def stubCalleesNi : Impl.AesOcb.X86.Callees :=
  ⟨⟨"vg_aes_encrypt_blocks_aesni", .block []⟩, ⟨"", .block []⟩, ⟨"", .block []⟩, ""⟩

-- OCB's own code, with the stubs, as literals for the kernel's evaluation.
materialize_code initStub := withStackScratch 2580 3 (Impl.AesOcb.X86.init stubCallees)
materialize_code sealStub := withStackScratch 2608 10 (Impl.AesOcb.X86.seal stubCallees)
materialize_code sealStubNi := withStackScratch 2608 10 (Impl.AesOcb.X86.seal stubCalleesNi)
materialize_code openStub := withStackScratch 2608 10 (Impl.AesOcb.X86.open stubCallees)
materialize_code openStubNi := withStackScratch 2608 10 (Impl.AesOcb.X86.open stubCalleesNi)

theorem init_side : scrubFSide (withStackScratch 2580 3 (Impl.AesOcb.X86.init stubCallees)) [] 2604 = true := by
  lit_decide

theorem seal_side : scrubFSide (withStackScratch 2608 10 (Impl.AesOcb.X86.seal stubCallees)) [] 2636 = true := by
  lit_decide

theorem sealNi_side :
    scrubFSide (withStackScratch 2608 10 (Impl.AesOcb.X86.seal stubCalleesNi)) [] 2636 = true := by
  lit_decide

theorem open_side : scrubFSide (withStackScratch 2608 10 (Impl.AesOcb.X86.open stubCallees)) [] 2636 = true := by
  lit_decide

theorem openNi_side :
    scrubFSide (withStackScratch 2608 10 (Impl.AesOcb.X86.open stubCalleesNi)) [] 2636 = true := by
  lit_decide

theorem init_fill (e d k : Impl.AesGcm.X86.Fn) (x : String) (he : calleeSide e.code 0 = true)
    (hk : calleeSide k.code 0 = true) :
    Fill 0 (withStackScratch 2580 3 (Impl.AesOcb.X86.init stubCallees))
      (withStackScratch 2580 3 (Impl.AesOcb.X86.init ⟨e, d, k, x⟩)) := by
  fill_calls

/-- `scrubFSide` of `vg_aes_ocb_init`, whatever the implementation. -/
theorem init_scrub (v : BlocksImpl) :
    scrubFSide (withStackScratch 2580 3 (Impl.AesOcb.X86.init (callees v))) [] 2604 = true :=
  scrubFSide_of_fill (init_fill _ _ _ _ (calleeSide_of_eq v.encStack v.encScrub)
    (calleeSide_of_eq v.expandStack v.expandScrub)) init_side

/-- `scrubFSide` of `vg_aes_ocb_seal`, whatever the implementation. -/
theorem seal_scrub (v : BlocksImpl) :
    scrubFSide (withStackScratch 2608 10 (Impl.AesOcb.X86.seal (callees v))) [] 2636 = true := by
  have he : calleeSide v.enc.code 0 = true := calleeSide_of_eq v.encStack v.encScrub
  by_cases h : Impl.AesOcb.X86.hardware (callees v) = true
  · exact scrubFSide_of_fill (n := 0) (by fill_calls) sealNi_side
  · exact scrubFSide_of_fill (n := 0) (by fill_calls) seal_side

/-- `scrubFSide` of `vg_aes_ocb_open`, whatever the implementation. -/
theorem open_scrub (v : BlocksImpl) :
    scrubFSide (withStackScratch 2608 10 (Impl.AesOcb.X86.open (callees v))) [] 2636 = true := by
  have he : calleeSide v.enc.code 0 = true := calleeSide_of_eq v.encStack v.encScrub
  have hd : calleeSide v.dec.code 0 = true := calleeSide_of_eq v.decStack v.decScrub
  by_cases h : Impl.AesOcb.X86.hardware (callees v) = true
  · exact scrubFSide_of_fill (n := 0) (by fill_calls) openNi_side
  · exact scrubFSide_of_fill (n := 0) (by fill_calls) open_side

/-! ## The functions as emitted -/

/-- `vg_aes_ocb_init` over `v` as emitted (`Impl.AesOcb.X86.Fn.init`)
meets its contract in constant time and returns without secret residue. -/
theorem init_scrubbed (v : BlocksImpl) :
    VerifiedScrubbed X86.target (Impl.AesOcb.X86.Fn.init (Proof.AesOcb.X86.callees v))
      (Spec.Ocb.initContract X86.abi (2604 + 32)) 0 :=
  framedWipedOf (Modes.ocbInit_local X86.abi) (by x86_frame_sat)
    (hc := (Frameable.of_scrub (init_scrub v) (Proof.CmacAes.Stream.X86.withStackScratch_spSafe (init_spSafe v))).scrubAll _) <|
    verifiedScrubbedAll (api := Spec.Ocb.initApi) {
        suffix := v.suffix
        code := withStackScratch 2580 3 (Impl.AesOcb.X86.init (callees v))
        verified := init_framed v
        spSafe := Proof.CmacAes.Stream.X86.withStackScratch_spSafe (init_spSafe v) }
      (initOut _) (W := 2604) (hs := init_scrub v)

/-- `vg_aes_ocb_seal` over `v` as emitted (`Impl.AesOcb.X86.Fn.«seal»`)
meets its contract in constant time and returns without secret residue. -/
theorem seal_scrubbed (v : BlocksImpl) :
    VerifiedScrubbed X86.target (Impl.AesOcb.X86.Fn.«seal» (Proof.AesOcb.X86.callees v))
      (Spec.Ocb.sealContract X86.abi (2636 + 48)) 0 :=
  framedWipedOf (Modes.ocbSeal_local X86.abi) (by x86_frame_sat [0, 10, 0, 1, 0, 0, 0, 0, 0, 16] using ⟨.inl rfl, by decide⟩)
    (hc := (Frameable.of_scrub (seal_scrub v) (Proof.CmacAes.Stream.X86.withStackScratch_spSafe (seal_spSafe v))).scrubAll _) <|
    verifiedScrubbedAll (api := Spec.Ocb.sealApi) {
        suffix := v.suffix
        code := withStackScratch 2608 10 (Impl.AesOcb.X86.seal (callees v))
        verified := Proof.AesOcb.seal_keyed (seal_framed v)
        spSafe := Proof.CmacAes.Stream.X86.withStackScratch_spSafe (seal_spSafe v) }
      (sealOut _) (W := 2636) (hs := seal_scrub v)

/-- `vg_aes_ocb_open` over `v` as emitted (`Impl.AesOcb.X86.Fn.«open»`)
meets its contract in constant time and returns without secret residue. -/
theorem open_scrubbed (v : BlocksImpl) :
    VerifiedScrubbed X86.target (Impl.AesOcb.X86.Fn.«open» (Proof.AesOcb.X86.callees v))
      (Spec.Ocb.openContract X86.abi (2636 + 48)) 32 :=
  framedWipedOf (Modes.ocbOpen_local X86.abi) (by x86_frame_sat [0, 10, 0, 1, 0, 0, 0, 0, 0, 16] using ⟨.inl rfl, by decide⟩)
    (hc := (Frameable.of_scrub (open_scrub v) (Proof.CmacAes.Stream.X86.withStackScratch_spSafe (open_spSafe v))).scrubAll _) <|
    verifiedScrubbedAll (api := Spec.Ocb.openApi) {
        suffix := v.suffix
        code := withStackScratch 2608 10 (Impl.AesOcb.X86.open (callees v))
        verified := Proof.AesOcb.open_keyed (open_framed v)
        spSafe := Proof.CmacAes.Stream.X86.withStackScratch_spSafe (open_spSafe v) }
      (openOut _) (W := 2636) (hs := open_scrub v)

/-- `Impl.AesOcb.X86.Fn.init` writes `esp` only in its frames and calls. -/
theorem init_fnSpSafe (v : BlocksImpl) :
    (Impl.AesOcb.X86.Fn.init (Proof.AesOcb.X86.callees v)).all (fun i => !X86.isa.writesSp i) = true :=
  X86.Scrub.framedWiped_spSafe <|
    scrubAll_spSafe (Proof.CmacAes.Stream.X86.withStackScratch_spSafe (init_spSafe v))

/-- `Impl.AesOcb.X86.Fn.«seal»` writes `esp` only in its frames and calls. -/
theorem seal_fnSpSafe (v : BlocksImpl) :
    (Impl.AesOcb.X86.Fn.seal (Proof.AesOcb.X86.callees v)).all (fun i => !X86.isa.writesSp i) = true :=
  X86.Scrub.framedWiped_spSafe <|
    scrubAll_spSafe (Proof.CmacAes.Stream.X86.withStackScratch_spSafe (seal_spSafe v))

/-- `Impl.AesOcb.X86.Fn.«open»` writes `esp` only in its frames and calls. -/
theorem open_fnSpSafe (v : BlocksImpl) :
    (Impl.AesOcb.X86.Fn.open (Proof.AesOcb.X86.callees v)).all (fun i => !X86.isa.writesSp i) = true :=
  X86.Scrub.framedWiped_spSafe <|
    scrubAll_spSafe (Proof.CmacAes.Stream.X86.withStackScratch_spSafe (open_spSafe v))

end VG.Proof.AesOcb.X86.Scrub
