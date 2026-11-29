module

public import VerifiedGarbage.Impl.AesGcmSiv.X86_64Reg

/-!
# AES-GCM-SIV in registers on x86-64, sharing its parts

`seal` and `open` in registers as emitted: with or without loops, each calls
the code that does not depend on them, functions that all of them share (the
keys, POLYVAL of a message, the tag and counter mode), where the functions of
`X86_64Reg.lean`, which the proofs run, hold it inline.
-/

@[expose] public section

namespace VG.Impl.AesGcmSiv.X86_64RegShared

open VG.X86_64
open VG.Impl.AesGcm.X86_64 (at_)
open VG.Impl.AesGcmSiv.X86_64 (tagO bO aadO alenO dataO lenO entry recv tagOut restore cmp okO)
open VG.Impl.AesGcmSiv.X86_64Reg
open VG.Impl.AesGcmSiv.X86_64Stitch (Loops)

/-- The keys, called. -/
def keysCall : Prog isa := .call "vg_aes_gcm_siv_reg_keys" keys

/-- `absorb four`, called. -/
def absorbCall (four : Bool) : Prog isa :=
  .call (if four then "vg_aes_gcm_siv_reg_absorb" else "vg_aes_gcm_siv_reg_absorb_aad") (absorb four)

/-- The tag at `W + o`, called: `seal`'s, or the one `open` compares. -/
def tagCall (o : Nat) : Prog isa :=
  .call (if o = tagO then "vg_aes_gcm_siv_reg_tag" else "vg_aes_gcm_siv_reg_tag_check") (tag o)

/-- Counter mode's blocks and last bytes, called. -/
def restCall : Prog isa := .call "vg_aes_gcm_siv_reg_crypt" cryptRest

/-- POLYVAL of the additional data, the data and the lengths, in `xmm2`. -/
def polyval : Prog isa :=
  .seq (.block (hkey ++ ([.mov .r12 (.mem (at_ .r15 aadO)), .mov .rbp (.mem (at_ .r15 alenO))] : List Instr)))
    (.seq (absorbCall false)
      (.seq (.block [.mov .r12 (.mem (at_ .r15 dataO)), .mov .rbp (.mem (at_ .r15 lenO))])
        (.seq (absorbCall true) (.block lens))))

/-- The data enciphered (or deciphered) in place, from the tag at `W`. -/
def crypt : Prog isa := .seq (.block ctrInit) restCall

/-- `vg_aes_gcm_siv_seal`. -/
def «seal» : Prog isa :=
  .seq (.block entry) (.seq keysCall (.seq polyval (.seq (tagCall tagO) (.seq crypt (.block (tagOut ++ restore))))))

/-- `open` up to the comparison of the tags. -/
def openHead (mid : Prog isa) : Prog isa :=
  .seq (.block entry) (.seq (.block recv) (.seq keysCall (.seq mid (.seq (tagCall bO) (.block cmp)))))

/-- `vg_aes_gcm_siv_open`. -/
def «open» : Prog isa := .seq (openHead (.seq crypt polyval)) openTail

/-! ## With loops on the data's 256-byte groups -/

/-- POLYVAL, the data's 256-byte groups with `L.hash`. -/
def polyvalL (L : Loops) : Prog isa :=
  .seq (.block (hkey ++ ([.mov .r12 (.mem (at_ .r15 aadO)), .mov .rbp (.mem (at_ .r15 alenO))] : List Instr)))
    (.seq (absorbCall false)
      (.seq (.block [.mov .r12 (.mem (at_ .r15 dataO)), .mov .rbp (.mem (at_ .r15 lenO))])
        (.seq (.block lenCmp)
          (.seq (.ite .b (.block []) (hashFront L))
            (.seq (absorbCall true) (.block lens))))))

/-- The data's groups enciphered by `L.ctr`, then the rest; and `zeroL`. -/
def ctrFront (L : Loops) : Prog isa :=
  .seq (.block ctrArgs) (.seq L.ctr (.seq (.seq (.block ctrBack) restCall) (.block zeroL)))

/-- Counter mode, the data's 256-byte groups with `L.ctr`. -/
def cryptL (L : Loops) : Prog isa :=
  .seq (.block lenCmp)
    (.ite .b crypt (ctrFront L))

/-- `vg_aes_gcm_siv_seal`, with the loops `L` from 256 bytes of data. -/
def sealL (L : Loops) : Prog isa :=
  .seq (.block entry)
    (.seq keysCall (.seq (polyvalL L) (.seq (tagCall tagO) (.seq (cryptL L) (.block (tagOut ++ restore))))))

/-- The data's groups deciphered and absorbed by `L.dec`, then the rest
deciphered. -/
def decFront (L : Loops) : Prog isa :=
  .seq (.block (putYH ++ ctrArgs)) (.seq L.dec (.seq (.block ctrBack) restCall))

/-- With 256 bytes of data or more: POLYVAL of the additional data, the data
deciphered and its groups absorbed, then the rest of the plaintext absorbed,
and the lengths; and `zeroL`. -/
def decL (L : Loops) : Prog isa :=
  .seq (.block (hkey ++ ([.mov .r12 (.mem (at_ .r15 aadO)), .mov .rbp (.mem (at_ .r15 alenO))] : List Instr)))
    (.seq (absorbCall false)
      (.seq (decFront L) (.seq (.block back) (.seq (absorbCall true) (.seq (.block lens) (.block zeroL))))))

/-- `vg_aes_gcm_siv_open`, with the loops `L` from 256 bytes of data. -/
def openL (L : Loops) : Prog isa :=
  .seq (openHead (.seq (.block lenCmp) (.ite .b (.seq crypt polyval) (decL L)))) openTail

end VG.Impl.AesGcmSiv.X86_64RegShared
