module

public import VerifiedGarbage.Impl.Ecdsa.Rfc6979.X86_64
public import VerifiedGarbage.Impl.ForwardCall.X86_64Slots
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.Frame.X86_64

/-!
# Deterministic ECDSA (RFC 6979) on x86-64: one signing function for each size of scalars

`vg_ecdsa_<curve>_sign`'s code (`Rfc6979.X86_64.signCode`) depends on the
curve through the size of its scalars (`w`, `Q`, `big`, `sh`), and through
three things it can read instead: the order `n`, which `reduce` subtracts, the
number of candidates to try, which `initCnt` stores, and the signature with a
given `k` (`core`), which `tryOne` calls. Here those are read from the frame
of the caller, above the return address, and the code that is left
(`driver`) is the same for every curve with scalars of that size: one
internal function, `vg_ecdsa_rfc6979_sign_q<Q>`, which each curve's
`vg_ecdsa_<curve>_sign` (`wrapper`) calls with them.

The caller's frame (`wrapper`), from its `rsp`, the words: `core`'s address
(`slotCore`), the number of candidates (`slotTries`), and, unless `big` (whose
code does not read `n`), the words of `n`, least significant first
(`slotN`). The code reads them where it would use them as constants:
`mov rdx, [rsp + o]` for `movabs rdx, nWord j` (`subWordS`),
`mov rax, [rsp + o]` for `mov eax, tries` (`initCntS`), and
`call qword ptr [rsp + o]` for `call core` (`tryOneS`), `o` the slot's offset
from `rsp` there.
-/

@[expose] public section

namespace VG.Impl.Ecdsa.Rfc6979.X86_64.Shared

open VG.X86_64
open VG.Impl.Ecdsa.Rfc6979.X86_64

/-- The bytes the driver's frame pushes (`Cfg.pushRs`). -/
def frameBytes : Nat := 8 * (28 + extra)

/-- The slots, by their offsets from `rsp` on the driver's entry (its
return address at 0): `core`'s address, the number of candidates, word `j`
of `n`. -/
def slotCore : Nat := 8
def slotTries : Nat := 16
def slotN (j : Nat) : Nat := 24 + 8 * j

end VG.Impl.Ecdsa.Rfc6979.X86_64.Shared

namespace VG.Impl.Ecdsa.Rfc6979.X86_64.Cfg

open VG.X86_64
open VG.Impl.Ecdsa.Rfc6979.X86_64.Shared (frameBytes slotCore slotTries slotN)

variable (c : Cfg)

/-- `subWord`, with `n`'s word read from its slot. -/
def subWordS (j : Nat) : List Instr :=
  c.loadWord j ++ ([.store (stk (fV + 8 * j)) .rax,
    .mov .rdx (.mem (stk (frameBytes + slotN j))), .alu (if j = 0 then .sub else .sbb) .rax (.reg .rdx),
    .store (stk (fK + 8 * j)) .rax] : List Instr)

/-- `reduce`, with `n` read from its slots. -/
def reduceS : List Instr :=
  fr .rsi fX ++ (List.range c.w).flatMap c.subWordS ++ ([.alu .sbb .rdx (.reg .rdx)] : List Instr) ++
    (List.range c.w).flatMap c.selWord

/-- `prepH`, with `n` read from its slots. -/
def prepHS : Prog isa := if c.big then c.prepC else .block c.reduceS

/-- `initCnt`, with the number of candidates read from its slot. -/
def initCntS : List Instr :=
  [.mov .rax (.mem (stk (frameBytes + slotTries))), .store (stk fCnt) .rax]

/-- `tryOne`, calling `core` through its slot. -/
def tryOneS : Prog isa :=
  .seq c.cand
  (.seq (.block c.coreArgs)
  (.seq (.icall (.callm (stk (frameBytes + slotCore))) c.coreN c.coreC (.block []))
  (.seq (.block goOn)
    (.ite .ne (.seq c.rekey (.block again)) (.block stop)))))

/-- `body`, with the curve's constants and `core` from the slots. -/
def bodyS : Prog isa :=
  .seq c.prepX
  (.seq c.prepHS
  (.seq (.block initKV)
  (.seq (c.rekeyFull 0)
  (.seq (c.rekeyFull 1)
  (.seq (.block initCntS)
  (.seq (.loop c.tryOneS .ne)
    (.block wipe)))))))

/-- The internal function's code. -/
def driver : Prog isa := .seq (.block entry) (.frame (.push pushRs) c.bodyS (.pop .rcx (28 + extra)))

/-- The internal function's name: one for each size of scalars. -/
def driverName : String := s!"vg_ecdsa_rfc6979_sign_q{c.len}"

/-- The data the slots hold: the number of candidates, then, unless `big`,
`n`'s words. -/
def dataVals : List (BitVec 64) :=
  BitVec.ofNat 64 c.tries :: if c.big then [] else (List.range c.w).map c.nWord

/-- The slots of the data, by their offsets from `rsp` on the driver's entry:
`dataVals`, a word each from `slotTries` up. -/
def dataSlots : List (Nat × BitVec 64) :=
  c.dataVals.zipIdx.map fun p => (8 * (p.2 + 2), p.1)

/-- The bytes of the caller's frame: the slots. -/
def wrapBytes : Nat := 8 * (1 + c.dataVals.length)

end VG.Impl.Ecdsa.Rfc6979.X86_64.Cfg

namespace VG.Impl.Ecdsa.Rfc6979.X86_64.Shared

open VG.X86_64

/-- The stores of the words `vs` into the words of the caller's frame from
word `j` up, through `rax`. -/
def valStores : Nat → List (BitVec 64) → List Instr
  | _, [] => []
  | j, v :: vs =>
    [if v.toNat < 2 ^ 32 then .mov32 .rax (.imm (BitVec.ofNat 32 v.toNat)) else .movImm64 .rax v,
      .store (Impl.Ecdsa.Rfc6979.X86_64.stk (8 * j)) .rax] ++ valStores (j + 1) vs

end VG.Impl.Ecdsa.Rfc6979.X86_64.Shared

namespace VG.Impl.Ecdsa.Rfc6979.X86_64.Cfg

open VG.X86_64
open VG.Impl.Ecdsa.Rfc6979.X86_64.Shared (frameBytes slotCore slotTries slotN valStores)

variable (c : Cfg)

/-- The stores of the data into the caller's frame, from its word 1 up. -/
def dataStores : List Instr := valStores 1 c.dataVals

/-- `vg_ecdsa_<curve>_sign`: `core`'s address and the data into a frame,
then the call of the driver. -/
def wrapper : Prog isa :=
  .frame (.subRsp c.wrapBytes)
    (.seq (.block (Impl.ForwardCall.X86_64.storeAddrs 0 [c.coreN] ++ c.dataStores)) (.call c.driverName c.driver))
    (.addRsp c.wrapBytes)

end VG.Impl.Ecdsa.Rfc6979.X86_64.Cfg

namespace VG.Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubAll)
open VG.Impl.Ecdsa.Rfc6979.X86_64 (Cfg)

/-- The stack it uses: the driver's (`c.stack`), the call's return address
and its frame. -/
def stack (c : Cfg) : Nat := c.stack + 8 + c.wrapBytes

/-- `vg_ecdsa_<curve>_sign`, as emitted: its code, then its cleanup. -/
def sign.body (c : Cfg) : Prog isa := scrubAll .sse 32 (stack c) (Cfg.wrapper c)

/-- `sign.body`, for a signature that uses `EVEX` instructions. -/
def signEvex.body (c : Cfg) : Prog isa := scrubAll .evex 32 (stack c) (Cfg.wrapper c)

/-- `sign.body`, for a signature that uses `VEX.256` instructions. -/
def signAvx.body (c : Cfg) : Prog isa := scrubAll .avx 32 (stack c) (Cfg.wrapper c)

/-- `sign.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def sign (c : Cfg) : Prog isa := Impl.Frame.X86_64.framed (sign.body c)

/-- `signEvex.body` in a frame with a record. -/
def signEvex (c : Cfg) : Prog isa := Impl.Frame.X86_64.framed (signEvex.body c)

/-- `signAvx.body` in a frame with a record. -/
def signAvx (c : Cfg) : Prog isa := Impl.Frame.X86_64.framed (signAvx.body c)

end VG.Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn
