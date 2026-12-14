module

public import VerifiedGarbage.Impl.Blowfish.X86_64.FbFinal
public import VerifiedGarbage.Impl.Blowfish.X86_64.Modes

/-!
# Blowfish on x86-64, sharing code

The modes of `Modes.lean` and `FbFinal.lean` as emitted: each calls the
core's block code, one function for both directions, where the functions
there, which the proofs run, hold it inline. The ECB functions likewise
call one function for both directions, which holds ECB's loop. Key expansion likewise calls one
function for its 521 encryptions, where `Impl.Blowfish.X86_64.expandKey`
holds that code inline twice.
-/

@[expose] public section

namespace VG.Impl.Blowfish.X86_64.Shared

open VG.X86_64

/-- Blowfish's core in the direction `up`, calling its block code. -/
def core (up : Bool) : Impl.Modes.X86_64.Core :=
  { dirCore up with crypt := .seq (.block (dirSet up)) (.call "vg_blowfish_mode_crypt" cryptBlock) }

/-- `vg_blowfish_ecb_encrypt`. -/
def ecbEncrypt : Prog isa := .seq (.block (dirSet true)) (.call "vg_blowfish_ecb_crypt" ecbBlocks)

/-- `vg_blowfish_ecb_decrypt`. -/
def ecbDecrypt : Prog isa := .seq (.block (dirSet false)) (.call "vg_blowfish_ecb_crypt" ecbBlocks)

/-- `vg_blowfish_cbc_encrypt_chained`. -/
def cbcEncryptChained : Prog isa := (core true).cbcEncryptChained modeRegs

/-- `vg_blowfish_cbc_decrypt_chained`. -/
def cbcDecryptChained : Prog isa := (core false).cbcDecryptChained modeRegs

/-- `vg_blowfish_ofb`. -/
def ofb : Prog isa := (core true).fb .ofb modeRegs

/-- `vg_blowfish_cfb64_encrypt`. -/
def cfbEncrypt : Prog isa := (core true).fb .cfbEnc modeRegs

/-- `vg_blowfish_cfb64_decrypt`. -/
def cfbDecrypt : Prog isa := (core true).fb .cfbDec modeRegs

/-- `vg_blowfish_cfb64_encrypt_final`. -/
def cfbEncryptFinal : Prog isa := (core true).fbFinal .cfbEnc modeRegs

/-- `vg_blowfish_cfb64_decrypt_final`. -/
def cfbDecryptFinal : Prog isa := (core true).fbFinal .cfbDec modeRegs

/-- `vg_blowfish_ofb_final`. -/
def ofbFinal : Prog isa := (core true).fbFinal .ofb modeRegs

/-- Key expansion's encryption of the halves under the schedule at `rdx`. -/
def keyCrypt : Prog isa := .call "vg_blowfish_key_encrypt" (cipher .rdx true)

/-- `Impl.Blowfish.X86_64.encryptP`, calling `keyCrypt`. -/
def encryptP : Prog isa :=
  .seq (.block [.mov32 .rdi (.imm 0), .mov32 .rsi (.imm 9)])
    (.loop (.seq keyCrypt (.block (storeP ++ ([.alu .add .rdi (.imm 8),
        .alu .sub .rsi (.imm 1)] : List Instr))))
      .ne)

/-- `Impl.Blowfish.X86_64.encryptS`, calling `keyCrypt`. -/
def encryptS : Prog isa :=
  .seq (.block [.mov32 .rdi (.imm 0), .mov32 .rsi (.imm 512)])
    (.loop (.seq keyCrypt
        (.seq (.block (storeS ++ ([.alu .add .rdi (.imm 2), .alu .test .rdi (.imm 255)] : List Instr)))
          (.seq (.ite .e (.block [.alu .add .rdi (.imm 768)]) (.block []))
            (.block [.alu .sub .rsi (.imm 1)]))))
      .ne)

/-- `vg_blowfish_expand_key`. -/
def expandKey : Prog isa :=
  .seq (.block initSchedule)
    (.seq keyP
      (.seq (.block (constants ++ [bin .pxor xL xL, bin .pxor xR xR])) (.seq encryptP encryptS)))

end VG.Impl.Blowfish.X86_64.Shared
