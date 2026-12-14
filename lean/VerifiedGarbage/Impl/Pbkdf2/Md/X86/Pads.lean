module

public import VerifiedGarbage.Impl.Pbkdf2.Md.X86

/-!
# HMAC's `init` with its two blocks in a function of their own: x86 (32-bit)

`Hash.hmacInit` (`Impl/Pbkdf2/Md/X86.lean`) writes the blocks `K₀ ⊕ ipad`
and `K₀ ⊕ opad` into the inner and outer states' buffers inline
(`Hash.blocks`). That code depends only on the sizes of the hash value and
of the block, so the members of a family that share them (the SHA-512
family) share it too: `Hash.hmacInitPads n` calls it as the internal
function `n` (`Hash.pads`) instead, after loading the key's address and
length from the stack into `edi` and `edx` (`Hash.keyRegs`), so that the
function reads no argument from the stack, whose offsets the call's return
address would move. `Hash.initWith` is `hmacInit` with any code in place of
the blocks: `hmacInit` is `initWith blocks`.
-/

@[expose] public section

namespace VG.Impl.Pbkdf2.Md.X86

open VG.X86
open VG.Impl.Pbkdf2.Stream.X86 (at_)

namespace Hash

variable (H : Hash)

/-- `hmacInit`, with `pads` in place of the blocks. -/
def initWith (pads : Prog isa) : Prog isa :=
  .seq (.block H.initPrologue)
  (.seq (H.st.callInit .ebx)
  (.seq (H.st.callInit .esi)
  (.seq pads
  (.seq H.cmp
  (.seq (.block H.toOuter)
  (.seq H.cmp
    (.block H.st.restore)))))))

/-- The key and its length, from the stack into `edi` and `edx`. -/
def keyRegs : List Instr := [.mov .edi (.mem (at_ .esp 12)), .mov .edx (.mem (at_ .esp 16))]

/-- `ipad` in every byte of the inner state's buffer, a word at a time; then
the key loop's count (whose flags skip the loop for an empty key) from
`edx`, and the start of the buffer. -/
def fillIpadR : List Instr :=
  .mov .ecx (.imm 0x36363636) :: (List.range (H.B / 4)).map (fun k => .store (at_ .ebx (H.N + 4 * k)) .ecx) ++
    ([.mov .ecx (.reg .edx), .mov .edx (.reg .ebx), .alu .add .edx (.imm (BitVec.ofNat 32 H.N)),
      .alu .test .ecx (.reg .ecx)] : List Instr)

/-- The two blocks, as `blocks` writes them, from the key in `edi` and its
length in `edx`: the code of the shared function. -/
def pads : Prog isa :=
  .seq (.block H.fillIpadR) (.seq (.ite .e (.block []) keyLoop) (.block H.fillOpad))

/-- `hmacInit`, whose blocks are a call of the function `n`, `pads`. -/
def hmacInitPads (n : String) : Prog isa :=
  H.initWith (.seq (.block keyRegs) (.call n H.pads))

end Hash

/-- The name of the SHA-512 family's `pads`. -/
def sha512PadsN : String := "vg_hmac_sha512_init_pads"

end VG.Impl.Pbkdf2.Md.X86
