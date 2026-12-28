module

public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.EcKey.Compressed.X86_64
public import VerifiedGarbage.Spec.Weierstrass

/-! # Coordinate recovery using the existing Montgomery field operations

The exponent, curve coefficients and P-224 nonresidue are materialized in
Lean. The shared ECDSA layout supplies the modulus, Montgomery constants,
field-operation variants and register saves. The only input is a public
compressed encoding; the output is checked before its validity mask is
applied to every byte.
-/

@[expose] public section

namespace VG.Impl.EcKey.Compressed.X86_64

open VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Weierstrass.X86_64
open VG.Impl.Weierstrass VG.Impl.Ecdsa.X86_64
open VG.Impl.Ecdh.X86_64 (R2P BP QXM QYM QY W0 W1 W2 W3)

/-- P-224's odd part of `p - 1`. Only that curve uses the descent. -/
def rootQ (c : Cfg) : Nat := (c.C.p - 1) / 2 ^ 96

/-- The extra constants, and the two possible compressed tags. -/
def decompressTag (c : Cfg) : List Instr :=
  [.movzx8 .rdx { base := .r9 }, .store (sc (c.sl D)) .rdx,
    .alu .and .rdx (.imm (-2)), .alu .xor .rdx (.imm 2),
    .alu .cmp .rdx (.imm 1), .alu .sbb .rdx (.reg .rdx)]

def decompressPeer (c : Cfg) : List Instr :=
  (Ecdh.X86_64.Cfg.consts c).flatMap (fun (i, x) => setConst c.n (c.sl i) x) ++
  decompressTag c ++ c.andFlag ++
  Ecdh.X86_64.Cfg.checkLtP c (c.sl E)

/-- `x R` and `(x³ + a x + b) R`. -/
def rhsOps (c : Cfg) : List FOp :=
  [.mul (c.sl QXM) (c.sl E) (c.sl R2P),
    .mul (c.sl W1) (c.sl QXM) (c.sl QXM),
    .mul (c.sl W2) (c.sl W1) (c.sl QXM),
    .mul (c.sl W1) (c.sl AP) (c.sl QXM),
    .add (c.sl W3) (c.sl W2) (c.sl W1),
    .add (c.sl W2) (c.sl W3) (c.sl BP)]

/-- The second table stays separate from the nine-word multiplication's
temporary area, which occupies part of the first table. -/
def rootPow (c : Cfg) (acc table : Nat) : PowCfg :=
  { M := c.MP', acc := c.sl acc, tmp := c.sl PT, base := c.sl W2,
    one := c.sl ONEP, bits := bitsAt c.n table, nbits := 64 * c.n }

def squareStep (c : Cfg) (slot : Nat) : Prog isa :=
  .block (opCode c.MP' (.mul (c.sl slot) (c.sl slot) (c.sl slot)) ++
    [.alu .sub .rbx (.imm 1), .alu .test .rbx (.reg .rbx)])

/-- Square `T3` `rbx` times, with zero iterations allowed. -/
def squarePower (c : Cfg) : Prog isa :=
  .seq (.block [.alu .test .rbx (.reg .rbx)])
    (.ite .e (.block []) (.loop (squareStep c T3) .ne))

/-- The power tested in one P-224 descent round. -/
def descentPower (c : Cfg) : Prog isa :=
  .seq (.block (copy c.n (c.sl T3) (c.sl T0) ++
    [.mov .rbx (.mem (sc (c.sl T2))), .alu .sub .rbx (.imm 1)])) (squarePower c)

def descentChoose (c : Cfg) : List Instr :=
  opCode c.MP' (.sub (c.sl W0) (c.sl T3) (c.sl ONEP)) ++
    Ecdh.X86_64.Cfg.zero c (c.sl W0) ++ [.mov .rcx (.reg .rdx)] ++
    sel c.n (c.sl T4) (c.sl T1) (c.sl ONEP)

def descentOps (c : Cfg) : List FOp :=
  [.mul (c.sl ACC) (c.sl ACC) (c.sl T4),
    .mul (c.sl T4) (c.sl T4) (c.sl T4),
    .mul (c.sl T0) (c.sl T0) (c.sl T4),
    .mul (c.sl T1) (c.sl T1) (c.sl T1)]

def descentCounter (c : Cfg) : List Instr :=
  [.mov .rbx (.mem (sc (c.sl T2))), .alu .sub .rbx (.imm 1),
    .store (sc (c.sl T2)) .rbx, .alu .test .rbx (.reg .rbx)]

/-- One round of the P-224 descent: `r` in `ACC`, `t` in `T0`, `c` in
`T1`, rounds remaining at `T2`, the tested power in `T3`, and `b` in `T4`. -/
def descentRound (c : Cfg) : Prog isa :=
  progs [descentPower c, .block (descentChoose c), fprogB c.MP' (descentOps c),
    .block (descentCounter c)]

/-- Materialize a public exponent and use the existing verified power loop. -/
def rootPower (c : Cfg) (e table : Nat) : Prog isa :=
  progs [.block (setConst c.n (c.sl EXPP) e),
    bits (c.sl EXPP) (bitsAt c.n table) (8 * c.n), pow (rootPow c ACC table)]

/-- `a^((Q+1)/2)` in `T5` and `a^Q` in `ACC`, for `a` in `W2` and odd `Q`:
`x = a^((Q-1)/2)`, then `x a` and `x (x a)`, their products calls of
`decFn`, if any (`coldFB`). -/
def tonelliPowers (c : Cfg) : Prog isa :=
  progs [rootPower c ((rootQ c - 1) / 2) 1,
    coldFB c.decFn c.MP' [.mul (c.sl T5) (c.sl ACC) (c.sl W2), .mul (c.sl ACC) (c.sl ACC) (c.sl T5)]]

def tonelliSetup (c : Cfg) : List Instr :=
  let zq := (Spec.Weierstrass.pow (Fin.ofNat c.C.p 11) (rootQ c)).val
  copy c.n (c.sl T0) (c.sl ACC) ++ copy c.n (c.sl ACC) (c.sl T5) ++
    setConst c.n (c.sl T1) (c.mont zq) ++ setConst 1 (c.sl T2) 95

def rootCandidate (c : Cfg) : Prog isa :=
  if c.C.p % 4 = 3 then rootPower c ((c.C.p + 1) / 4) 2
  else
    progs [tonelliPowers c, .block (tonelliSetup c), .loop (descentRound c) .ne]

/-- The mismatch mask between the recovered canonical `y` and the tag. -/
def parityMask (c : Cfg) : List Instr :=
  [.mov .rdx (.mem (sc (c.sl QY))), .alu .xor .rdx (.mem (sc (c.sl D))),
    .alu .and .rdx (.imm 1), .alu32 .xor .rcx (.reg .rcx), .alu .sub .rcx (.reg .rdx)]

def selectRoot (c : Cfg) : Prog isa :=
  progs [coldFB c.decFn c.MP' [.mul (c.sl QY) (c.sl ACC) (c.sl ONE)],
    .block (opCode c.MP' (.sub (c.sl W0) (c.sl ZERO) (c.sl QY)) ++
      parityMask c ++ sel c.n (c.sl QY) (c.sl QY) (c.sl W0))]

def checkRootOps (c : Cfg) : List FOp :=
  [.mul (c.sl QYM) (c.sl QY) (c.sl R2P),
    .mul (c.sl W1) (c.sl QYM) (c.sl QYM),
    .sub (c.sl W3) (c.sl W1) (c.sl W2)]

def checkRootChecks (c : Cfg) : List Instr :=
  Ecdh.X86_64.Cfg.checkZero c (c.sl W3) ++ (parityMask c ++
    ([.mov .rdx (.reg .rcx), .alu .xor .rdx (.imm (-1))] ++ c.andFlag))

/-- Check the chosen root's square and parity, including the odd-zero
case, before any output is accepted. -/
def checkRoot (c : Cfg) : Prog isa :=
  .seq (coldFB c.decFn c.MP' (checkRootOps c)) (.block (checkRootChecks c))

/-- `out` back from `xmm10`, where the setup keeps it, then `04 ‖ x ‖ y` (or zeros) and the
saved registers. -/
def decompressFinish (c : Cfg) : List Instr :=
  [.movqR .rsi .xmm10, .mov .rcx (.mem (sc (c.sl FLAG))), .mov32 .rax (.imm 4),
    .alu .and .rax (.reg .rcx), .store8 { base := .rsi } .rax] ++
  storeBytes c.C.len c.n .rsi 1 (c.sl E) ++
  storeBytes c.C.len c.n .rsi (1 + c.C.len) (c.sl QY) ++
  [.mov .rax (.reg .rcx), .alu .and .rax (.imm 1)] ++
  Cfg.saved.map (fun (r, d) => .mov r (.mem (sc d)))

/-- Decompression with the square root's code `cand`: recover and validate the
coordinate before writing any output. -/
def decompressWith (c : Cfg) (cand : Prog isa) : Prog isa :=
  progs [.block args, c.setupC none, .block (decompressPeer c),
    coldFB c.decFn c.MP' (rhsOps c), .seq cand (.seq (selectRoot c) (checkRoot c)),
    .block (decompressFinish c)]

def decompress (c : Cfg) : Prog isa := decompressWith c (rootCandidate c)

/-! ## The square root's power with its multiply as a call

On a curve with `p ≡ 3 (mod 4)` whose products modulo `p` are a function
(`MP'.fn`), the power of `rootPower` runs its multiply by the base as a
call of it (`opProg`); its square stays written out. -/

/-- `powBody` with its multiply by the base by `opProg`, a call where `P.M`
names the function of its products. -/
def powBodyC (P : PowCfg) : Prog isa :=
  .seq (.block ([.alu .sub .rbx (.imm 1)] ++ Mont.X86_64.mul P.M P.acc P.acc P.acc)) <|
  .seq (opProg P.M (.mul P.tmp P.acc P.base)) <|
    .block (bitMask P.bits ++ sel P.M.n P.acc P.acc P.tmp ++ [.alu .test .rbx (.reg .rbx)])

/-- `pow` over `powBodyC`. -/
def powC (P : PowCfg) : Prog isa :=
  .seq (.block (copy P.M.n P.acc P.one ++ [.mov32 .rbx (.imm (BitVec.ofNat 32 P.nbits))]))
    (.loop (powBodyC P) .ne)

/-- `rootPower` over `powC`. -/
def rootPowerC (c : Cfg) (e table : Nat) : Prog isa :=
  progs [.block (setConst c.n (c.sl EXPP) e),
    bits (c.sl EXPP) (bitsAt c.n table) (8 * c.n), powC (rootPow c ACC table)]

/-- `decompress` for `p ≡ 3 (mod 4)`, its square root by `rootPowerC`. -/
def decompressC (c : Cfg) : Prog isa := decompressWith c (rootPowerC c ((c.C.p + 1) / 4) 2)

/-! ## The square root's power by a chain

For a `p` whose `(p + 1) / 4` has long runs of equal bits, a fixed chain of
squarings with few products between them. -/

/-- A step of the chain: slot `out` becomes `[a]^(2^(n + 1)) · [b]`. -/
structure ChainStep where
  out : Nat
  a : Nat
  n : Nat
  b : Nat

/-- `T3` squared `rbx` times, one function for all steps. -/
def squaresFn (c : Cfg) : Prog isa :=
  .call (c.partName (if c.adx then "sqr_n_adx" else "sqr_n")) (.loop (squareStep c T3) .ne)

/-- `T3 = [a]²`, squared `n` times more. -/
def chainSquares (c : Cfg) (a n : Nat) : Prog isa :=
  .seq (opProg c.MP' (.mul (c.sl T3) (c.sl a) (c.sl a)))
    (if n = 0 then .block [] else .seq (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 n))]) (squaresFn c))

def chainStep (c : Cfg) (s : ChainStep) : Prog isa :=
  .seq (chainSquares c s.a s.n) (opProg c.MP' (.mul (c.sl s.out) (c.sl T3) (c.sl s.b)))

def chain (c : Cfg) : List ChainStep → Prog isa
  | [] => .block []
  | s :: ss => .seq (chainStep c s) (chain c ss)

/-- The chain for P-384's `(p + 1) / 4 = 2^30 (2^64 (2^33 (2^255 - 1) + 2^32 - 1) + 1)`,
from the base in `W2` to `ACC`; `x_k` is the base to the power `2^k - 1`. -/
def chainP384 : List ChainStep :=
  [⟨T0, W2, 0, W2⟩,      -- `x_2`
    ⟨T1, T0, 0, W2⟩,     -- `x_3`
    ⟨ACC, T1, 2, T1⟩,    -- `x_6`
    ⟨ACC, ACC, 5, ACC⟩,  -- `x_12`
    ⟨T2, ACC, 2, T1⟩,    -- `x_15`
    ⟨ACC, T2, 14, T2⟩,   -- `x_30`
    ⟨T4, ACC, 1, T0⟩,    -- `x_32`
    ⟨ACC, ACC, 29, ACC⟩, -- `x_60`
    ⟨ACC, ACC, 59, ACC⟩, -- `x_120`
    ⟨ACC, ACC, 119, ACC⟩, -- `x_240`
    ⟨ACC, ACC, 14, T2⟩,  -- `x_255`
    ⟨ACC, ACC, 32, T4⟩, ⟨ACC, ACC, 63, W2⟩, ⟨ACC, ACC, 29, ONEP⟩]

/-- `decompress` with its square root by a chain. -/
def decompressChain (c : Cfg) (ss : List ChainStep) : Prog isa := decompressWith c (chain c ss)

end VG.Impl.EcKey.Compressed.X86_64

namespace VG.Impl.EcKey.Compressed.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubAll)

/-- `vg_ec_<curve>_decompress_public_key` as emitted, with the configuration `c`: its code, then its cleanup. -/
def decompress.body (c : VG.Impl.Ecdsa.X86_64.Cfg) : Prog isa := scrubAll .sse 32 8 (_root_.VG.Impl.EcKey.Compressed.X86_64.decompress c)

/-- `decompress.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def decompress (c : VG.Impl.Ecdsa.X86_64.Cfg) : Prog isa := Impl.Frame.X86_64.framed (decompress.body c)


/-- `vg_ec_<curve>_decompress_public_key` as emitted for a curve with
`p ≡ 3 (mod 4)` (`decompressC`): its code, then its cleanup. -/
def decompressC.body (c : VG.Impl.Ecdsa.X86_64.Cfg) : Prog isa := scrubAll .sse 32 8 (_root_.VG.Impl.EcKey.Compressed.X86_64.decompressC c)

/-- `decompressC.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def decompressC (c : VG.Impl.Ecdsa.X86_64.Cfg) : Prog isa := Impl.Frame.X86_64.framed (decompressC.body c)

/-- `vg_ec_<curve>_decompress_public_key` as emitted with its square root by a
chain (`decompressChain`): its code, then its cleanup. -/
def decompressChain.body (c : VG.Impl.Ecdsa.X86_64.Cfg) (ss : List ChainStep) : Prog isa :=
  scrubAll .sse 32 8 (_root_.VG.Impl.EcKey.Compressed.X86_64.decompressChain c ss)

/-- `decompressChain.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def decompressChain (c : VG.Impl.Ecdsa.X86_64.Cfg) (ss : List ChainStep) : Prog isa :=
  Impl.Frame.X86_64.framed (decompressChain.body c ss)

end VG.Impl.EcKey.Compressed.X86_64.Fn
