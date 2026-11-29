module

public import VerifiedGarbage.Impl.AesOcb.X86_64AesNi

/-!
# AES-OCB in AES-NI registers on x86-64, sharing its parts

`seal` and `open` as emitted: each calls the code of `Ktop` and of `HASH`,
functions they share, where those of `X86_64AesNi.lean`, which the proofs
run, hold it inline.
-/

@[expose] public section

namespace VG.Impl.AesOcb.X86_64AesNiShared

open VG.X86_64
open VG.Impl.AesOcb.X86_64 (ld entry tagOut recv cmp mask restore tagO t2O)
open VG.Impl.AesOcb.X86_64AesNi

/-- `Ktop`, called. -/
def ktopCall : Prog isa := .call "vg_aes_ocb_aesni_ktop" ktop

/-- `HASH`, called. -/
def hashCall : Prog isa := .call "vg_aes_ocb_aesni_hash" hash

/-- `mid`, calling `HASH`. -/
def mid (enc : Bool) : Prog isa :=
  .seq (.block (lmore ++ ctab ++ keys))
    (.seq hashCall
      (.seq (.block nonce)
        (if enc then .block [] else .seq (.block imcPtr) Aes.X86_64.AesNi.imcKeys)))

/-- `front`, calling `Ktop` and `HASH`. -/
def front (enc : Bool) (d : Nat) : Prog isa :=
  .seq (.block entry) (.seq ktopCall (.seq (mid enc) (.seq (body enc) (tag d))))

/-- `vg_aes_ocb_seal_aesni`. -/
def «seal» : Prog isa := .seq (front true tagO) (.seq tagOut (.block restore))

/-- `vg_aes_ocb_open_aesni`. -/
def «open» : Prog isa :=
  .seq (front false t2O) (.seq recv (.seq cmp (.seq mask (.block ([ld .rax .r15 tagO] ++ restore)))))

end VG.Impl.AesOcb.X86_64AesNiShared
