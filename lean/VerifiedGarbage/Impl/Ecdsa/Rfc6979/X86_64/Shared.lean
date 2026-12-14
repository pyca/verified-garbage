module

public import VerifiedGarbage.Impl.Ecdsa.Rfc6979.X86_64
public import VerifiedGarbage.Impl.ForwardCall.X86_64Slots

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

end VG.Impl.Ecdsa.Rfc6979.X86_64.Cfg

namespace VG.Impl.Ecdsa.Rfc6979.X86_64.Shared

open VG.X86_64

/-- The bytes of a caller's frame whose slots are `core`'s address and the
words `vals`. -/
def wbytes (vals : List (BitVec 64)) : Nat := 8 * (1 + vals.length)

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
open VG.Impl.Ecdsa.Rfc6979.X86_64.Shared (frameBytes slotCore slotTries slotN valStores wbytes)

variable (c : Cfg)

/-- The bytes of the caller's frame: the slots. -/
def wrapBytes : Nat := wbytes c.dataVals

/-- The stores of the data into the caller's frame, from its word 1 up. -/
def dataStores : List Instr := valStores 1 c.dataVals

/-- A caller of a driver `drv`, named `name`: `core`'s address and the words
`vals` into a frame, then the call. -/
def wrapperX (vals : List (BitVec 64)) (name : String) (drv : Prog isa) : Prog isa :=
  .frame (.subRsp (wbytes vals))
    (.seq (.block (Impl.ForwardCall.X86_64.storeAddrs 0 [c.coreN] ++ valStores 1 vals)) (.call name drv))
    (.addRsp (wbytes vals))

/-- `vg_ecdsa_<curve>_sign`: `core`'s address and the data into a frame,
then the call of the driver. -/
def wrapper : Prog isa := c.wrapperX c.dataVals c.driverName c.driver

end VG.Impl.Ecdsa.Rfc6979.X86_64.Cfg

namespace VG.Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubAll)
open VG.Impl.Ecdsa.Rfc6979.X86_64 (Cfg)

/-- The stack it uses: the driver's (`c.stack`), the call's return address
and its frame. -/
def stack (c : Cfg) : Nat := c.stack + 8 + c.wrapBytes

/-- `vg_ecdsa_<curve>_sign`, as emitted: its code, then its cleanup. -/
def sign (c : Cfg) : Prog isa := scrubAll .sse 32 (stack c) (Cfg.wrapper c)

/-- `sign`, for a signature that uses `EVEX` instructions. -/
def signEvex (c : Cfg) : Prog isa := scrubAll .evex 32 (stack c) (Cfg.wrapper c)

/-- `sign`, for a signature that uses `VEX.256` instructions. -/
def signAvx (c : Cfg) : Prog isa := scrubAll .avx 32 (stack c) (Cfg.wrapper c)

end VG.Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn

/-! ## One signing function for every curve whose scalars are not `big`

`vg_ecdsa_rfc6979_sign` (`Cfg.driverG`) is the driver with the size of the
scalars `Q` read from a slot too, so that it is the same code for every curve
but P-521: the caller's frame holds `core`'s address, the number of
candidates, `Q` (`slotQ`) and `n`'s words (`slotNG`). Where the driver of one
size of scalars unrolls a word or byte loop `Q` times, this one loops:

* `prepXG`: `X` as in `prepX`, with the word below `X` cleared too, and its
  bytes' place computed from `Q`;
* `reduceG`: `reduce` as two loops over the `w = ⌈Q / 8⌉` words, the borrow
  kept in `r10` (`0` or all ones) between them and the mask after them;
  the top word of four bytes (`Q % 8 = 4`) is read as eight, the four below
  `X` zero;
* `msgG`: `msg`'s two copies by `cpLoop`, `Q` bytes each;
* `updMArgsG`, `finArgsG`: the length `1 + 2 Q` from `Q`'s slot;
* `tStepG`: `T`'s length compared with `Q`'s slot.
-/

namespace VG.Impl.Ecdsa.Rfc6979.X86_64.Shared

open VG.X86_64
open VG.Impl.Ecdsa.Rfc6979.X86_64

/-- `Q`'s slot, by its offset from `rsp` on the driver's entry. -/
def slotQ : Nat := 24
/-- The slot of word `j` of `n`. -/
def slotNG (j : Nat) : Nat := 32 + 8 * j

/-- `[rsp + frameBytes + slotQ]`: `Q`, in the frame's body. -/
def qOp : MemOp := stk (frameBytes + slotQ)

/-- `[rsp + 8 r8 + d]`: word `r8` of the frame's words at `d`. -/
def stkIx (d : Nat) : MemOp := { base := .rsp, index := some .r8, scale := 8, disp := d }

/-- The arguments of `X`'s copy: `X` and the word below it cleared; then
`rcx = min(D, Q)`, the digest in `rsi`, `X + Q - rcx` in `rdi` and `r8 = 0`. -/
def xArgsG : List Instr :=
  ([.alu32 .xor .rax (.reg .rax)] : List Instr) ++ (List.range 10).map (fun j => .store (stk (fX - 8 + 8 * j)) .rax) ++
    ([.mov .rcx (.mem (stk fDl)), .mov .rax (.mem qOp), .alu .cmp .rcx (.reg .rax),
      .cmov .ae .rcx (.reg .rax), .mov .rdi (.reg .rsp), .alu .add .rdi (.imm (BitVec.ofNat 32 fX)),
      .alu .add .rdi (.reg .rax), .alu .sub .rdi (.reg .rcx), .mov .rsi (.mem (stk fDigest)),
      .alu32 .xor .r8 (.reg .r8)] : List Instr)

/-- `X`: `Q - min(D, Q)` zero bytes, then the digest's leftmost `min(D, Q)`. -/
def prepXG : Prog isa := .seq (.block xArgsG) Cfg.cpLoop

/-- Before `reduceG`'s first loop: `rcx = w`, `rsi = X + Q - 8`, the borrow
`r10 = 0` and `r8 = 0`. -/
def redInit : List Instr :=
  [.mov .rcx (.mem qOp), .alu .add .rcx (.imm 7), .shift .shr .rcx 3,
    .mov .rsi (.reg .rsp), .alu .add .rsi (.imm (BitVec.ofNat 32 (fX - 8))), .alu .add .rsi (.mem qOp),
    .alu32 .xor .r10 (.reg .r10), .alu32 .xor .r8 (.reg .r8)]

/-- (The body of `reduceG`'s first loop.) Word `r8` of `X` (big-endian at `rsi`) to `V`'s place, and it minus
word `r8` of `n`, with the borrow `r10`, to `K`'s; the borrow out to `r10`. -/
def subBody : List Instr :=
  [.mov .rax (.mem (at_ .rsi 0)), .bswap .rax, .store (stkIx fV) .rax,
    .alu .add .r10 (.reg .r10), .alu .sbb .rax (.mem (stkIx (frameBytes + slotNG 0))), .alu .sbb .r10 (.reg .r10),
    .store (stkIx fK) .rax, .alu .sub .rsi (.imm 8)]

/-- Before the second loop: `rdi = h + Q - 8`, `r8 = 0`. -/
def selInit : List Instr :=
  [.mov .rdi (.reg .rsp), .alu .add .rdi (.imm (BitVec.ofNat 32 (fH - 8))), .alu .add .rdi (.mem qOp),
    .alu32 .xor .r8 (.reg .r8)]

/-- Word `r8` of the result, by the mask `r10`, big-endian to `rdi`. -/
def selBody : List Instr :=
  [.mov .rax (.mem (stkIx fV)), .mov .rdx (.mem (stkIx fK)), .alu .xor .rax (.reg .rdx),
    .alu .and .rax (.reg .r10), .alu .xor .rax (.reg .rdx), .bswap .rax, .store (at_ .rdi 0) .rax,
    .alu .sub .rdi (.imm 8)]

/-- `h`: `X` minus `n` if that does not borrow, big-endian into `h`. -/
def reduceG : Prog isa :=
  .seq (.block redInit) (.seq (Impl.Mgf1.X86_64.byteLoop subBody (.reg .rcx))
    (.seq (.block selInit) (Impl.Mgf1.X86_64.byteLoop selBody (.reg .rcx))))

/-- The message `b ‖ d ‖ h` at `scratch + sMsg`, with `scratch` in `rdi`
and `d` in `rsi`: `b`, then `Q` bytes of each by `cpLoop`. -/
def msgG (b : Nat) : Prog isa :=
  .seq (.block [.mov32 .rax (.imm (BitVec.ofNat 32 b)), .store8 (at_ .rdi sMsg) .rax,
      .alu .add .rdi (.imm (BitVec.ofNat 32 (sMsg + 1))), .mov .rcx (.mem qOp), .alu32 .xor .r8 (.reg .r8)])
  (.seq Cfg.cpLoop
  (.seq (.block [.mov .rsi (.reg .rsp), .alu .add .rsi (.imm (BitVec.ofNat 32 fH)), .alu .add .rdi (.reg .rcx),
      .alu32 .xor .r8 (.reg .r8)])
    Cfg.cpLoop))

/-- `updMArgs (1 + 2 Q)`, with `Q` from its slot. -/
def updMArgsG : List Instr :=
  Cfg.scr .rdi sInner ++ ([.mov .rsi (.mem (stk fBl)), .alu .add .rsi (.mem (stk fDl))] : List Instr) ++
    Cfg.scr .rdx sMsg ++ ([.mov .rcx (.mem qOp), .alu .add .rcx (.reg .rcx), .alu .add .rcx (.imm 1)] : List Instr) ++
    Cfg.scr .r8 sWork

/-- `finArgs (1 + 2 Q) fK`, with `Q` from its slot. -/
def finArgsG : List Instr :=
  Cfg.scr .rdi sInner ++ Cfg.scr .rsi sOuter ++
    ([.mov .rdx (.mem (stk fBl)), .alu .add .rdx (.mem (stk fDl)), .alu .add .rdx (.mem qOp),
      .alu .add .rdx (.mem qOp), .alu .add .rdx (.imm 1)] : List Instr) ++ Cfg.fr .rcx fK ++ Cfg.scr .r8 sWork

/-- `tStep`, comparing with `Q`'s slot. -/
def tStepG : List Instr :=
  [.mov .rax (.mem (stk fTlen)), .alu .add .rax (.mem (stk fDl)), .store (stk fTlen) .rax,
    .alu .cmp .rax (.mem qOp)]

/-- `core`'s arguments, with the digest `X`. -/
def coreArgsG : List Instr :=
  ([.mov .rdi (.mem (stk fOut)), .mov .rsi (.mem (stk fD))] : List Instr) ++ Cfg.fr .rdx fX ++ Cfg.fr .rcx fT ++
    ([.mov .r8 (.mem (stk fScratch))] : List Instr)

end VG.Impl.Ecdsa.Rfc6979.X86_64.Shared

namespace VG.Impl.Ecdsa.Rfc6979.X86_64.Cfg

open VG.X86_64
open VG.Impl.Ecdsa.Rfc6979.X86_64.Shared

variable (c : Cfg)

/-- `hmacK fresh (1 + 2 Q)`, with `Q` from its slot. -/
def hmacKG (fresh : Bool) : Prog isa :=
  .seq (if fresh then c.initK else restore)
    (.seq c.updV (.seq (.seq (.block updMArgsG) (tcall 1 c.f.upd)) (.seq (.block finArgsG) (tcall 2 c.f.fin))))

/-- `rekeyFull b`, with `Q` from its slot. -/
def rekeyFullG (b : Nat) : Prog isa :=
  .seq (.block msgPtrs) (.seq (msgG b) (.seq (c.hmacKG (b = 0)) c.hmacVS))

/-- `candStep`, comparing with `Q`'s slot. -/
def candStepG : Prog isa := .seq c.hmacVR (.seq (.block keepArgs) (.seq cpLoop (.block tStepG)))

/-- `cand`, for scalars that are not `big`. -/
def candG : Prog isa := .seq (.block tInit) (.loop c.candStepG .b)

/-- `tryOneS`, for scalars that are not `big`. -/
def tryOneG : Prog isa :=
  .seq c.candG
  (.seq (.block coreArgsG)
  (.seq (.icall (.callm (stk (frameBytes + slotCore))) c.coreN c.coreC (.block []))
  (.seq (.block goOn)
    (.ite .ne (.seq c.rekey (.block again)) (.block stop)))))

/-- The frame's body, with `Q` from its slot. -/
def bodyG : Prog isa :=
  .seq prepXG
  (.seq reduceG
  (.seq (.block initKV)
  (.seq (c.rekeyFullG 0)
  (.seq (c.rekeyFullG 1)
  (.seq (.block initCntS)
  (.seq (.loop c.tryOneG .ne)
    (.block wipe)))))))

/-- `vg_ecdsa_rfc6979_sign`'s code. -/
def driverG : Prog isa := .seq (.block entry) (.frame (.push pushRs) c.bodyG (.pop .rcx (28 + extra)))

/-- Its name. -/
def driverNameG : String := "vg_ecdsa_rfc6979_sign"

/-- The data the slots hold: the number of candidates, `Q`, then `n`'s words. -/
def dataValsG : List (BitVec 64) :=
  BitVec.ofNat 64 c.tries :: BitVec.ofNat 64 c.len :: (List.range c.w).map c.nWord

/-- The bytes of the caller's frame. -/
def wrapBytesG : Nat := wbytes c.dataValsG

/-- `vg_ecdsa_<curve>_sign`, calling `vg_ecdsa_rfc6979_sign`. -/
def wrapperG : Prog isa := c.wrapperX c.dataValsG Cfg.driverNameG c.driverG

end VG.Impl.Ecdsa.Rfc6979.X86_64.Cfg

namespace VG.Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubAll)
open VG.Impl.Ecdsa.Rfc6979.X86_64 (Cfg)

/-- The stack `signG` uses. -/
def stackG (c : Cfg) : Nat := c.stack + 8 + c.wrapBytesG

/-- `vg_ecdsa_<curve>_sign` over `vg_ecdsa_rfc6979_sign`, as emitted. -/
def signG (c : Cfg) : Prog isa := scrubAll .sse 32 (stackG c) (Cfg.wrapperG c)

end VG.Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn
