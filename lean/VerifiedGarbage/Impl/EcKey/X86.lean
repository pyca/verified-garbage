module

public import VerifiedGarbage.Impl.Ecdsa.X86

/-!
# Elliptic curve public keys on x86 (32-bit)

`vg_ec_<curve>_public_key(out, d, scratch) -> eax` (cdecl: the arguments at
`[esp + 4]` to `[esp + 12]`), for a curve of `n` 64-bit words, from the code
of ECDSA's signature (`Impl/Ecdsa/X86.lean`), as on x86-64 and AArch64
(`Impl/EcKey/AArch64.lean`):

1. the signature's code up to `Z^(p-2)`, with its setup reading the working
   space from `scratch` and `k`, `d` and the hash all from `d`
   (`Args.publicKey`): its tables of bits, `Q = [d]G` by its ladder (calling
   the point functions, `Impl/Weierstrass/X86/LadderP.lean`), and its power;
2. `x = X Z^(p-2)` and `y = Y Z^(p-2)`, each left Montgomery's form by a
   multiplication by 1;
3. the flag, `d` in `[1, n-1]` and `Z ≠ 0`, as a mask, selects `04 ‖ x ‖ y`
   or zeros for `out` (big-endian, through `ebx`), and is returned as 0 or 1.

`Z = 0` iff `Q = O`, which the flag rejects as the specification does
(it cannot happen for `d` in `[1, n-1]`, as `G` has the prime order `n`).
Everything is computed whatever the flag, and only the pointers may affect
timing.
-/

@[expose] public section

namespace VG.Impl.EcKey.X86

open VG.X86 VG.Impl.Mont.X86 VG.Impl.Mont VG.Impl.Weierstrass.X86 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.X86

/-! Slots of the signature's layout that the public key does not otherwise use. -/

/-- `Y Z^(p-2)`, in Montgomery form. -/
def YM : Nat := RM
/-- `y`. -/
def Y : Nat := SS

/-- The public key's arguments: `(out, d, scratch)`, with `k` and the hash
both `d`. -/
abbrev Args.publicKey : Args := { sc := 2, k := 1, d := 1, e := 1, hs := none, t₂ := false }

namespace Cfg

variable (c : Impl.Ecdsa.X86.Cfg)

/-- The signature's code up to `Z^(p-2)`, with the public key's arguments. -/
def upToPow : Prog isa :=
  .seq (.block (c.setupWith Args.publicKey)) <|
  .seq (bits (c.sl K) (bitsAt c.n 0) (8 * c.n)) <|
  .seq (bits (c.sl EXPP) (bitsAt c.n 1) (8 * c.n)) <|
  .seq (bits (c.sl EXPN) (bitsAt c.n 2) (8 * c.n)) <|
  .seq (c.gen Args.publicKey.ao) <|
  .seq c.pPow (.block [])

/-- `04 ‖ x ‖ y` (or zeros) to `out` (through `ebx`), the flag's low bit to
`eax`, and the callee-saved registers restored. -/
def finishWith (x y : Nat) : List Instr :=
  ([.mov .ecx (.mem (sc (c.sl FLAG))), .mov .ebx (.mem (Cfg.argOp 0)), .mov .eax (.imm 4),
    .alu .and .eax (.reg .ecx), .store8 (at_ .ebx 0) .al] : List Instr) ++
  storeBytes c.C.len c.n .ebx 1 (c.sl x) ++ storeBytes c.C.len c.n .ebx (1 + c.C.len) (c.sl y) ++
  ([.mov .eax (.reg .ecx), .alu .and .eax (.imm 1)] : List Instr) ++ Impl.Ecdsa.X86.Cfg.restore

def finish : List Instr := finishWith c X Y

/-- `x = X Z⁻¹` and `y = Y Z⁻¹`, with `Z⁻¹ R` in `ACC`, out of Montgomery
form, the checks of `d` and `Z`, and the result. -/
def middle : Prog isa :=
  progs [Mont.mulCall c.SP (c.sl XM) (c.sl RX) (c.sl ACC),
    Mont.mulCall c.SP (c.sl X) (c.sl XM) (c.sl ONE),
    Mont.mulCall c.SP (c.sl YM) (c.sl RY) (c.sl ACC),
    Mont.mulCall c.SP (c.sl Y) (c.sl YM) (c.sl ONE),
    c.rangeCall "d" (c.sl D), .block (c.checkNonzero (c.sl RZ) ++ finish c)]

/-- `vg_ec_<curve>_public_key`. -/
def publicKey : Prog isa := .seq (upToPow c) (middle c)

/-- Fixed-base comb with the same public-key result and scratch layout. -/
def publicKeyComb : Prog isa := .seq c.tableAddr <|
  .seq (c.prepareWith Args.publicKey) <|
  .seq c.gMul <|
  .seq c.pPow (middle c)

end Cfg

end VG.Impl.EcKey.X86
