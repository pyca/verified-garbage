module

public import VerifiedGarbage.Impl.TripleDes.X86_64.BitslicedAvx512
public import VerifiedGarbage.Spec.TripleDes.Contract

/-!
# Triple DES ECB on x86-64, calling one copy of each width's code

`vg_triple_des_ecb_{en,de}crypt_scratch(schedule = rdi, data = rsi, n = rdx, scratch = rcx)`
is the SSE2 code (batches of 128 blocks, then the 64-block code), with its
working space as an argument. Every ECB function calls it for the blocks it
leaves, in place of a copy of that code: the baseline function for all of
them, the AVX2 one after its batches of 256 blocks, and the AVX-512 one
after its batches of 512 and then of 256. The frame around each
(`withStackScratchWiped`) allocates the working space, whose pointer stays in
`rcx` for the calls.

At each width, the 16 rounds of a pass, with the exchange of the halves
after them (`rounds…`), and the transposition (`transpose…`) are functions
that the code of both directions calls: the directions differ only in the
keys' order, which `passStart` puts in registers or the scratch buffer.
`Bitslice.ecb`, `BitsliceSse.ecb`, `BitsliceAvx2.ecb` and
`BitsliceAvx512.ecb` are the same code with every call inlined, which the
proofs verify.
-/

@[expose] public section

namespace VG.Impl.TripleDes.X86_64.EcbCall

open VG.X86_64
open VG.Spec.TripleDes (Direction)

/-! ## The 64-block code -/

/-- A call of a pass's rounds. -/
def rounds64 : Prog isa := .call "vg_triple_des_rounds_64"
  (.seq (.loop (.block Bitslice.roundPair) .ne) (.block (Bitslice.swapHalves ++ Bitslice.passEnd)))

/-- A call of the transposition. -/
def transpose64 : Prog isa := .call "vg_triple_des_transpose_64" (.block Bitslice.transpose)

/-- `Bitslice.batch`. -/
def batch64 (d : Direction) : Prog isa :=
  .seq Bitslice.batchSize (.seq Bitslice.copyIn (.seq transpose64 (.seq (.block Bitslice.passesStart)
    (.seq (.loop (.seq (Bitslice.passStart d) rounds64) .ne) (.seq transpose64
      (.seq Bitslice.copyOut (.block Bitslice.batchEnd)))))))

/-- `Bitslice.ecb`. -/
def ecb64 (d : Direction) : Prog isa :=
  .seq (.block Bitslice.setup) (.seq (.ite .e (.block []) (.loop (batch64 d) .ne)) (.block Bitslice.restore))

/-! ## The wider code -/

/-- A call of a pass's rounds on 128 blocks. -/
def rounds128 : Prog isa := .call "vg_triple_des_rounds_128"
  (.seq (.loop (.block BitsliceSse.round) .ne)
    (.block (BitsliceSse.swapHalves ++ ([.alu .sub .r11 (.imm 1)] : List Instr))))

/-- A call of the transposition of 128 blocks. -/
def transpose128 : Prog isa := .call "vg_triple_des_transpose_128" BitsliceSse.transpose

/-- `BitsliceSse.wide`. -/
def wide128 (d : Direction) : Prog isa :=
  .seq (.block [.alu .cmp .rdx (.imm 128)])
    (.ite .b (.block [])
      (.seq (.block [.store BitsliceSse.rbxSave .rbx, .store BitsliceSse.r12Save .r12, .store BitsliceSse.r13Save .r13])
        (.seq (.loop (.seq transpose128
            (.seq (.block (BitsliceSse.bcast BitsliceSse.ones (BitVec.allOnes 64) ++ ([.mov .r11 (.imm 3)] : List Instr)))
              (.seq (.loop (.seq (BitsliceSse.passStart d) rounds128) .ne)
                (.seq transpose128
                  (.block [.alu .add .rsi (.imm 1024), .alu .sub .rdx (.imm 128), .alu .cmp .rdx (.imm 128)]))))) .ae)
          (.block [.mov .rbx (.mem BitsliceSse.rbxSave), .mov .r12 (.mem BitsliceSse.r12Save),
            .mov .r13 (.mem BitsliceSse.r13Save)]))))

/-- A call of a pass's rounds on 256 blocks. -/
def rounds256 : Prog isa := .call "vg_triple_des_rounds_256"
  (.seq (.loop (.block BitsliceAvx2.round) .ne)
    (.block (BitsliceAvx2.swapHalves ++ ([.alu .sub .r11 (.imm 1)] : List Instr))))

/-- A call of the transposition of 256 blocks. -/
def transpose256 : Prog isa := .call "vg_triple_des_transpose_256" BitsliceAvx2.transpose

/-- `BitsliceAvx2.wide`. -/
def wide256 (d : Direction) : Prog isa :=
  .seq (.block [.alu .cmp .rdx (.imm 256)])
    (.ite .b (.block [])
      (.seq (.block [.store BitsliceAvx2.rbxSave .rbx, .store BitsliceAvx2.r12Save .r12, .store BitsliceAvx2.r13Save .r13])
        (.seq (.loop (.seq transpose256
            (.seq (.block (BitsliceAvx2.bcast BitsliceAvx2.ones (BitVec.allOnes 64) ++ ([.mov .r11 (.imm 3)] : List Instr)))
              (.seq (.loop (.seq (BitsliceAvx2.passStart d) rounds256) .ne)
                (.seq transpose256
                  (.block [.alu .add .rsi (.imm 2048), .alu .sub .rdx (.imm 256), .alu .cmp .rdx (.imm 256)]))))) .ae)
          (.block [.mov .rbx (.mem BitsliceAvx2.rbxSave), .mov .r12 (.mem BitsliceAvx2.r12Save),
            .mov .r13 (.mem BitsliceAvx2.r13Save), .vop .vzeroupper]))))

/-- A call of a pass's rounds on 512 blocks. -/
def rounds512 : Prog isa := .call "vg_triple_des_rounds_512"
  (.seq (.loop (.block BitsliceAvx512.round) .ne)
    (.block (BitsliceAvx512.swapHalves ++ ([.alu .sub .r11 (.imm 1)] : List Instr))))

/-- A call of the transposition of 512 blocks. -/
def transpose512 : Prog isa := .call "vg_triple_des_transpose_512" BitsliceAvx512.transpose

/-- `BitsliceAvx512.wide`. -/
def wide512 (d : Direction) : Prog isa :=
  .seq (.block [.alu .cmp .rdx (.imm 512)])
    (.ite .b (.block [])
      (.seq (.block [.store BitsliceAvx512.rbxSave .rbx, .store BitsliceAvx512.r12Save .r12,
          .store BitsliceAvx512.r13Save .r13])
        (.seq (.loop (.seq transpose512
            (.seq (.block [.mov .r11 (.imm 3)])
              (.seq (.loop (.seq (BitsliceAvx512.passStart d) rounds512) .ne)
                (.seq transpose512
                  (.block [.alu .add .rsi (.imm 4096), .alu .sub .rdx (.imm 512), .alu .cmp .rdx (.imm 512)]))))) .ae)
          (.block [.mov .rbx (.mem BitsliceAvx512.rbxSave), .mov .r12 (.mem BitsliceAvx512.r12Save),
            .mov .r13 (.mem BitsliceAvx512.r13Save), .vop .vzeroupper]))))

/-! ## The functions -/

/-- The core's code. -/
def core (d : Direction) : Prog isa := .seq (wide128 d) (ecb64 d)

/-- The core's name. -/
def coreName : Direction → String
  | .encrypt => "vg_triple_des_ecb_encrypt_scratch"
  | .decrypt => "vg_triple_des_ecb_decrypt_scratch"

/-- A call of the core. -/
def coreCall (d : Direction) : Prog isa := .call (coreName d) (core d)

/-- The baseline ECB functions' code in their frame. -/
def sse (d : Direction) : Prog isa := coreCall d

/-- The AVX2 ones'. -/
def avx2 (d : Direction) : Prog isa := .seq (wide256 d) (coreCall d)

/-- The AVX-512 ones'. -/
def avx512 (d : Direction) : Prog isa := .seq (wide512 d) (avx2 d)

def sseEncrypt : Prog isa := sse .encrypt
def sseDecrypt : Prog isa := sse .decrypt
def avx2Encrypt : Prog isa := avx2 .encrypt
def avx2Decrypt : Prog isa := avx2 .decrypt
def avx512Encrypt : Prog isa := avx512 .encrypt
def avx512Decrypt : Prog isa := avx512 .decrypt

end VG.Impl.TripleDes.X86_64.EcbCall
