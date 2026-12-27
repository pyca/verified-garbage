module

public import VerifiedGarbage.Impl.Pbkdf2.Stream.X86

/-!
# PBKDF2-HMAC over any streaming hash function: x86 (32-bit) implementation of the whole derivation

`pbkdf2(password, password_len, salt, salt_len, c, out, out_len, scratch)`,
every argument on the stack (cdecl), computes PBKDF2-HMAC (RFC 8018 §5.2)
from the verified functions of one hash function (`Fns`): its streaming
`init`, `update` and `finalize`, HMAC's `init` and `finalize`, and PBKDF2's
`iterate`. The same algorithm as on x86-64 (`VG.Impl.Pbkdf2.Md.X86_64`):

* the key is the password, or its digest if it is longer than a block
  (`init`, `update`, `finalize` into `scratch`);
* HMAC's `init` makes the key's inner and outer streaming states, one after
  the other in `scratch` (as `iterate` takes them), and the inner one is
  copied and absorbs the salt once (`update`);
* each block `i` of the output copies that state, absorbs `INT (i)` into it
  (`update`) and computes `U₁` with HMAC's `finalize`; `T` starts as `U₁`,
  `iterate` runs the other `c - 1` steps, and as much of `T` as the output
  still needs is copied to `out`.

`scratch` starts with the working space of the functions we call (`8 W`
bytes); then come our caller's `ebx`, `esi`, `edi` and `ebp` (as in HMAC's
code, `VG.Impl.Pbkdf2.Stream.X86.Hash.saved`), the key's two states, the
salted inner state, a working state, `U`, `T`, the hashed password (the `F`
bytes `finalize` writes), `INT (i)` and the bytes of output written. Every call passes its arguments in a
frame of their own, pushed last to first, which the pop loads into `eax`.
Our arguments are read from the stack whenever they are needed. `ebx` is
always `scratch` (`ebp` is never written but to restore it); in the loop
over the blocks, `INT (i)` (big-endian) and the bytes of output written are
kept in `scratch` and updated in place. The functions we call preserve
`ebx`, `esi`, `edi` and `ebp`; `esi` and `edi` pass arguments. Every address
and branch depends only on the pointers, the lengths and `c`.
-/

@[expose] public section

namespace VG.Impl.Pbkdf2.Whole.X86

open VG.X86
open VG.Impl.Pbkdf2.Stream.X86 (Hash copy scr at_)

/-- The functions PBKDF2 calls, for one hash function: its streaming
functions (`H`, with their sizes), the words of working space every function
we call gets (`W`, the hash function's `VG.Spec.Hmac.Instance.scratch`), and
HMAC's `init` and `finalize` and PBKDF2's `iterate`, with their names. -/
structure Fns where
  H : Hash
  W : Nat
  hiN : String
  hiC : Prog isa
  hfN : String
  hfC : Prog isa
  itN : String
  itC : Prog isa
  /-- The name of HMAC's `init` for a key of any length with its working
  space as an argument (`hmacInitAny`), which the tables of `Hmac` hold. -/
  hiAnyN : String := ""

namespace Fns

variable (F : Fns)

/-- The layout of the start of `scratch`, as in HMAC's code: the working
space of the functions we call, then our caller's registers (`L.saved`),
then our buffers (from `L.buf`). -/
def L : Hash := { F.H with W := F.W }

/-- The key's inner and outer states, the salted inner state and the working state. -/
def st0O : Nat := F.L.buf
def st1O : Nat := F.st0O + F.H.S
def stSO : Nat := F.st1O + F.H.S
def stWO : Nat := F.stSO + F.H.S

/-- `U`, `T`, the hashed password and `INT (i)`. -/
def uO : Nat := F.stWO + F.H.S
def tO : Nat := F.uO + F.H.D
def hkO : Nat := F.tO + F.H.D
def intO : Nat := F.hkO + F.H.F

/-- The bytes of output written, in the loop over the blocks, after `INT (i)`. -/
def dnO : Nat := F.intO + 4

/-- Argument `i`, on the stack. -/
def argM (i : Nat) : Src := .mem (at_ .esp (4 + 4 * i))

/-- Our caller's registers into `scratch`, which `ebx` then holds. -/
def prologue : List Instr := ([.mov .eax (argM 7)] : List Instr) ++ F.L.save ++ ([.mov .ebx (.reg .eax)] : List Instr)

/-- `password_len`, compared with `B + 1`. -/
def cmpPw : List Instr := [.mov .ecx (argM 1), .alu .cmp .ecx (.imm (BitVec.ofNat 32 (F.H.B + 1)))]

/-- A password longer than a block: its digest is the key. -/
def hashKey : Prog isa :=
  .seq (.block (scr .edi F.stWO .ebx))
  (.seq (F.H.callInit .edi)
  (.seq (.block [.mov .eax (.imm 0), .mov .esi (.imm 0), .mov .ecx (argM 1), .mov .edx (argM 0)])
  (.seq (.frame (.push [.ebx, .ecx, .edx, .eax, .esi, .edi]) (.call F.H.updN F.H.updC) (.pop .eax 6))
  (.seq (.block (([.mov .eax (argM 1), .mov .ecx (.imm 0)] : List Instr) ++ scr .edx F.hkO .ebx))
  (.seq (.frame (.push [.ebx, .edx, .ecx, .eax, .edi]) (.call F.H.finN F.H.finC) (.pop .eax 5))
    (.block (scr .edx F.hkO .ebx ++ ([.mov .ecx (.imm (BitVec.ofNat 32 F.H.D))] : List Instr))))))))

/-- The key, at `edx`, of `ecx` bytes. -/
def key : Prog isa :=
  .seq (.block F.cmpPw) (.ite .ae F.hashKey (.block [.mov .edx (argM 0)]))

/-- HMAC's states for the key, and the inner one after the salt. -/
def setup : Prog isa :=
  .seq (.block (scr .edi F.st0O .ebx ++ scr .esi F.st1O .ebx))
  (.seq (.frame (.push [.ebx, .ecx, .edx, .esi, .edi]) (.call F.hiN F.hiC) (.pop .eax 5))
  (.seq (copy .ebx F.st0O .ebx F.stSO F.H.S)
  (.seq (.block (scr .edi F.stSO .ebx ++ ([.mov .eax (.imm 0), .mov .esi (.imm (BitVec.ofNat 32 F.H.B)),
      .mov .ecx (argM 3), .mov .edx (argM 2)] : List Instr)))
    (.frame (.push [.ebx, .ecx, .edx, .eax, .esi, .edi]) (.call F.H.updN F.H.updC) (.pop .eax 6)))))

/-- `INT (1)`, no bytes written, and whether `out_len` is 0. -/
def loopInit : List Instr :=
  [.mov .eax (.imm 1), .bswap .eax, .store (at_ .ebx F.intO) .eax, .mov .eax (.imm 0), .store (at_ .ebx F.dnO) .eax,
    .mov .ecx (argM 6), .alu .test .ecx (.reg .ecx)]

/-- `update`'s arguments: the working state, the bytes it has absorbed, and `INT (i)`. -/
def updArgs : List Instr :=
  scr .edi F.stWO .ebx ++ ([.mov .esi (argM 3), .alu .add .esi (.imm (BitVec.ofNat 32 F.H.B)), .mov .eax (.imm 0),
    .mov .ecx (.imm 4)] : List Instr) ++ scr .edx F.intO .ebx

/-- HMAC's `finalize`'s arguments: the working state, the outer state, the
bytes absorbed and `U`. -/
def finArgs : List Instr :=
  scr .edx F.stWO .ebx ++ scr .esi F.st1O .ebx ++ ([.mov .eax (argM 3), .alu .add .eax (.imm (BitVec.ofNat 32 (F.H.B + 4))),
    .mov .ecx (.imm 0)] : List Instr) ++ scr .edi F.uO .ebx

/-- `iterate`'s arguments: the key's states, `U`, `c - 1` and `T`. -/
def iterArgs : List Instr :=
  scr .esi F.st0O .ebx ++ scr .eax F.uO .ebx ++ ([.mov .ecx (argM 4), .alu .sub .ecx (.imm 1)] : List Instr) ++ scr .edx F.tO .ebx

/-- The bytes of output written, into `eax`. -/
def ldDone : List Instr := [.mov .eax (.mem (at_ .ebx F.dnO))]

/-- The bytes of `T` the output still needs, `min (out_len - eax, D)`, in `ecx`. -/
def outLen : Prog isa :=
  .seq (.block [.mov .ecx (argM 6), .alu .sub .ecx (.reg .eax), .alu .cmp .ecx (.imm (BitVec.ofNat 32 F.H.D))])
    (.ite .b (.block []) (.block [.mov .ecx (.imm (BitVec.ofNat 32 F.H.D))]))

/-- The loop copying `esi` bytes of `T` to `edi` (`out` plus the bytes written, `eax`). -/
def outLoop : Prog isa :=
  .seq (.block [.mov .esi (.reg .ecx), .mov .edi (argM 5), .alu .add .edi (.reg .eax), .mov .ecx (.imm 0)])
    (.loop (.block [.mov .eax (.reg .ebx), .alu .add .eax (.reg .ecx), .movzx8 .edx (at_ .eax F.tO),
      .mov .eax (.reg .edi), .alu .add .eax (.reg .ecx), .store8 (at_ .eax 0) .dl,
      .alu .add .ecx (.imm 1), .alu .cmp .ecx (.reg .esi)]) .ne)

/-- The bytes written, the next `INT (i)`, and whether the output is complete. -/
def advance : List Instr :=
  [.mov .ecx (.mem (at_ .ebx F.dnO)), .alu .add .ecx (.reg .esi), .store (at_ .ebx F.dnO) .ecx,
    .mov .eax (.mem (at_ .ebx F.intO)), .bswap .eax, .alu .add .eax (.imm 1),
    .bswap .eax, .store (at_ .ebx F.intO) .eax, .mov .eax (argM 6), .alu .cmp .ecx (.reg .eax)]

/-- One block of the output. -/
def block : Prog isa :=
  .seq (copy .ebx F.stSO .ebx F.stWO F.H.S)
  (.seq (.block F.updArgs)
  (.seq (.frame (.push [.ebx, .ecx, .edx, .eax, .esi, .edi]) (.call F.H.updN F.H.updC) (.pop .eax 6))
  (.seq (.block F.finArgs)
  (.seq (.frame (.push [.ebx, .edi, .ecx, .eax, .esi, .edx]) (.call F.hfN F.hfC) (.pop .eax 6))
  (.seq (copy .ebx F.uO .ebx F.tO F.H.D)
  (.seq (.block F.iterArgs)
  (.seq (.frame (.push [.ebx, .edx, .ecx, .eax, .esi]) (.call F.itN F.itC) (.pop .eax 5))
  (.seq (.block F.ldDone)
  (.seq F.outLen
  (.seq F.outLoop
    (.block F.advance)))))))))))

def pbkdf2 : Prog isa :=
  .seq (.block F.prologue)
  (.seq F.key
  (.seq F.setup
  (.seq (.block F.loopInit)
  (.seq (.ite .e (.block []) (.loop F.block .ne))
    (.block (F.L.restore .ebx))))))

end Fns

end VG.Impl.Pbkdf2.Whole.X86
