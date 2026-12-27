module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Sign.Frag
public import VerifiedGarbage.Impl.MlDsa.X86_64.Verify.Frag
public import VerifiedGarbage.Spec.MlDsa.Contract
public import VerifiedGarbage.Impl.Zeroize.X86_64

/-!
# ML-DSA on x86-64: `vg_mldsa{44,65,87}_sign_message` and `_verify_message_cached`

`sign_message(sk = rdi, msg = rsi, msg_len = rdx, ctx = rcx, ctx_len = r8,
rnd = r9, sig = [rsp + 8], scratch = [rsp + 16]) -> eax` (and `sign_message_prepared_matrix`, the
same with a matrix key) and
`verify_message_cached(pk = rdi, msg = rsi, msg_len = rdx, ctx = rcx,
ctx_len = r8, sig = r9, scratch = [rsp + 8], tr = [rsp + 16]) -> eax`:
`ML-DSA.Sign` and `ML-DSA.Verify` (FIPS 204 Algorithms 2 and 3), as calls of the sponge functions and of the
functions on `μ` (`vg_mldsa*_sign`, `vg_mldsa*_verify`), named `n` and with
the code `c`. Both call the sponge functions of their variant (`Sponge`),
verification through its slots (`Verify.Caller`), since its variants share
this code.

If `ctx_len ≥ 256` they return 2 at once. Otherwise they push a frame of
nine words, which hold the arguments (at the offsets `f*`, from `rsp`) and,
at `rsp`, the two bytes `0 ‖ ctx_len` of the formatted message (the push of
a zero, then a byte store); the frame is popped into `r11`, which keeps the
result in `rax`. The 1 KiB after the working space of the function on `μ`
(at `oE W`, from `scratch`, for a working space of `W` words) holds the Keccak state (200 bytes), the sponge
functions' working space (640 bytes) and `μ` (64 bytes); signing zeroes it
before it returns (`wipeE`).

* Signing computes `μ = H(tr ‖ 0 ‖ ctx_len ‖ ctx ‖ M, 64)`, with `tr` the 64
  bytes of `sk` at 64, and calls `vg_mldsa*_sign_with_cache(sk, μ, rnd, sig, scratch, flag)`, with the
  key's flag (`flagAt`), which is 0 for an encoded key; with a matrix key whose flag is 0, it returns 0 instead
  (`callFlag`).
* Verification computes `μ` likewise from the 64 bytes `tr = H(pk, 64)` at
  `tr`, which its caller keeps, and calls
  `vg_mldsa*_verify_with_cache(pk, μ, sig, scratch, flag)`, with the key's flag.

Each call's arguments are moved into their registers from the frame (a slot,
or a slot plus an offset), as immediates, from `rsp` (the two bytes of the
formatted message) or from `rax` (the position the previous sponge function
returned). Every address and branch depends only on the pointers and the
lengths, and the calls' own leakage.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Message

open VG.X86_64
open VG.Spec.MlDsa (Params)

/-- `[rsp + d]`. -/
def stk (d : Nat) : MemOp := { base := .rsp, disp := d }

/-! ## The frame -/

/-- The slots of the frame, from `rsp`: the two bytes of the formatted
message, `scratch`, `rnd`, `sig`, `ctx_len`, `ctx`, `msg_len`, `msg`, and
the key. -/
def fHdr : Nat := 0
def fScr : Nat := 8
def fRnd : Nat := 16
def fSig : Nat := 24
def fCtxLen : Nat := 32
def fCtx : Nat := 40
def fLen : Nat := 48
def fMsg : Nat := 56
def fKey : Nat := 64

/-- The registers signing pushes (the first at `rsp + 64`), with `sig` in
`r10`, `scratch` in `r11` and 0 in `rax`. -/
def signRegs : List Reg := [.rdi, .rsi, .rdx, .rcx, .r8, .r10, .r9, .r11, .rax]

/-- The registers verification pushes, with `scratch` in `r11`, `tr` in `r10`
(in the slot of `rnd`) and 0 in `rax`. -/
def verifyRegs : List Reg := [.rdi, .rsi, .rdx, .rcx, .r8, .r9, .r10, .r11, .rax]

/-- Where the 1 KiB of the external functions starts in `scratch`: after the
working space of the functions on `μ`, of `W` words. -/
def oE (W : Nat) : Nat := 8 * W

/-! ## Calls -/

/-- An argument of a call. -/
inductive Arg
  /-- The slot at `rsp + f`. -/
  | slot (f : Nat)
  /-- The slot at `rsp + f`, plus `o`. -/
  | slotOff (f o : Nat)
  /-- An immediate. -/
  | imm (v : Nat)
  /-- `rsp`. -/
  | sp
  /-- `rax`. -/
  | ret

/-- Move the argument `a` into `d`. -/
def Arg.mov (d : Reg) : Arg → List Instr
  | .slot f => [.mov d (.mem (stk f))]
  | .slotOff f o => [.mov d (.mem (stk f)), .alu .add d (.imm (BitVec.ofNat 32 o))]
  | .imm v => [.mov32 d (.imm (BitVec.ofNat 32 v))]
  | .sp => [.mov d (.reg .rsp)]
  | .ret => [.mov d (.reg .rax)]

/-- The argument registers, in order. -/
abbrev argRegs6 : List Reg := [.rdi, .rsi, .rdx, .rcx, .r8, .r9]

/-- Move the arguments into their registers. -/
def setArgs (as : List Arg) : List Instr := (argRegs6.zip as).flatMap fun (d, a) => a.mov d

/-- A call of `c`, named `n`, with the arguments `as`, made by `cl`. -/
def callA (n : String) (c : Prog isa) (as : List Arg) (cl : String → Prog isa → Prog isa := .call) : Prog isa :=
  .seq (.block (setArgs as)) (cl n c)

/-- A call of `c`, named `n`, with the arguments `as`, the first of them a key of the form `key` whose
encoding has `len` bytes, and with the key's flag in `d`, made by `cl`. -/
def callK (n : String) (c : Prog isa) (as : List Arg) (d : Reg) (len : Nat) (key : KeyForm)
    (cl : String → Prog isa → Prog isa := .call) : Prog isa :=
  .seq (.block (setArgs as)) (.seq (.block (flagAt d .rdi len key)) (cl n c))

/-! ## The sponge -/

/-- The sponge functions `vg_keccak_absorb_scratch`, `_pad_scratch` and
`_squeeze_scratch` over an implementation of Keccak-f[1600], and what their
names end with. -/
structure Sponge where
  absorb : Prog isa
  pad : Prog isa
  squeeze : Prog isa
  sfx : String

/-- Those the verification over `P` calls. -/
def Sponge.ofVerify (P : Verify.Prims) : Sponge where
  absorb := P.absorb
  pad := P.pad
  squeeze := P.squeeze
  sfx := P.ksfx

/-- Those the signing over `P` calls. -/
def Sponge.ofPrims (P : Sign.Prims) : Sponge where
  absorb := P.absorb
  pad := P.pad
  squeeze := P.squeeze
  sfx := P.ksfx

/-- How the sponge functions are called: directly, or as `Verify.verify`'s are. -/
abbrev direct : Verify.Caller := fun _ => .call

section
variable (S : Sponge) (W : Nat)

/-- The Keccak state, the sponge functions' working space and `μ`. -/
def aSt : Arg := .slotOff fScr (oE W)
def aKs : Arg := .slotOff fScr (oE W + 200)
def aMu : Arg := .slotOff fScr (oE W + 840)

/-- The Keccak state, zeroed. -/
def zeroSt : Prog isa :=
  .seq (.block ((aSt W).mov .rdi))
    (.block (.mov32 .rax (.imm 0) :: Impl.MlDsa.X86_64.Sign.zeroSt .rdi 0))

/-- Absorb `len` bytes at `src`, at the position `pos` of the block (rate 136). -/
def kabs (src len pos : Arg) (cl : Verify.Caller := direct) : Prog isa :=
  callA ("vg_keccak_absorb_scratch" ++ S.sfx) S.absorb [aSt W, .imm 136, pos, src, len, aKs W] (cl 9)

/-- Pad at the position `pos`, with the suffix of SHAKE. -/
def kpad (pos : Arg) (cl : Verify.Caller := direct) : Prog isa :=
  callA ("vg_keccak_pad_scratch" ++ S.sfx) S.pad [aSt W, .imm 136, pos, .imm 0x1f, aKs W] (cl 10)

/-- Squeeze 64 bytes from position 0 to `μ`. -/
def ksqz (cl : Verify.Caller := direct) : Prog isa :=
  callA ("vg_keccak_squeeze_scratch" ++ S.sfx) S.squeeze [aSt W, .imm 136, .imm 0, aMu W, .imm 64, aKs W] (cl 11)

/-- The 1 KiB after the working space zeroed by `vg_zeroize_core`, with the
result kept meanwhile in `r10`, which it does not write. -/
def wipeE : Prog isa :=
  .seq (.block [.mov .r10 (.reg .rax)])
    (.seq (callA "vg_zeroize_core" Impl.Zeroize.X86_64.zeroize [aSt W, .imm 1024]) (.block [.mov .rax (.reg .r10)]))

/-- `μ = H(tr ‖ 0 ‖ ctx_len ‖ ctx ‖ M, 64)`, for the 64 bytes `tr` at `tr`. -/
def muHash (tr : Arg) (cl : Verify.Caller := direct) : Prog isa :=
  .seq (zeroSt W) (.seq (kabs S W tr (.imm 64) (.imm 0) cl) (.seq (kabs S W .sp (.imm 2) (.imm 64) cl)
    (.seq (kabs S W (.slot fCtx) (.slot fCtxLen) (.imm 66) cl) (.seq (kabs S W (.slot fMsg) (.slot fLen) .ret cl)
      (.seq (kpad S W .ret cl) (ksqz S W cl))))))

end

/-! ## The functions -/

/-- The second byte of the formatted message, `ctx_len`. -/
def setHdr : List Instr := [.store8 (stk (fHdr + 1)) .r8]

/-- If `ctx_len < 256`, push the frame of `rs` (after `pre`) around `body`;
otherwise return 2. -/
def top (pre : List Instr) (rs : List Reg) (body : Prog isa) : Prog isa :=
  .seq (.block [.alu .cmp .r8 (.imm 256)])
    (.ite .b (.seq (.block pre) (.frame (.push rs) (.seq (.block setHdr) body) (.pop .r11 9)))
      (.block [.mov32 .rax (.imm 2)]))

/-- `vg_mldsa*_sign_message` or `vg_mldsa*_sign_message_prepared_matrix` (by the form of the key, `key`) for the parameter set `p`, calling the signing
function on `μ` `c`, named `n`, with the flag in `r9`, and hashing with the
sponge functions `S`. -/
def signMessage (S : Sponge) (n : String) (c : Prog isa) (p : Params) (key : KeyForm) : Prog isa :=
  top [.mov .r10 (.mem (stk 8)), .mov .r11 (.mem (stk 16)), .mov32 .rax (.imm 0)] signRegs
    (.seq (muHash S (signWords p key) (.slotOff fKey 64))
      (.seq (callK n c [.slot fKey, aMu (signWords p key), .slot fRnd, .slot fSig, .slot fScr] .r9 p.skLen key
        (callFlag .r9 key)) (wipeE (signWords p key))))

/-- `vg_mldsa*_verify_message_cached` or `vg_mldsa*_verify_message_prepared_matrix` (by the form of the
key, `key`) for the parameter set `p`, calling the
verification function on `μ` `c`, named `n`, with the flag in `r8`, and hashing with the sponge
functions `S`, called by `cl`. -/
def verifyMessageCached (S : Sponge) (n : String) (c : Prog isa) (p : Params) (key : KeyForm)
    (cl : Verify.Caller := direct) : Prog isa :=
  top [.mov .r11 (.mem (stk 8)), .mov .r10 (.mem (stk 16)), .mov32 .rax (.imm 0)] verifyRegs
    (.seq (muHash S (verifyWords p key) (.slot fRnd) cl)
      (callK n c [.slot fKey, aMu (verifyWords p key), .slot fSig, .slot fScr] .r8 p.pkLen key
        (callFlag .r8 key)))

end VG.Impl.MlDsa.X86_64.Message
