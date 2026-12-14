module

public import VerifiedGarbage.Impl.Rsa.X86.KeyRt
public import VerifiedGarbage.Impl.Rsa.X86.KeyCheck
public import VerifiedGarbage.Impl.Rsa.X86.WordModRt

/-! # Validation of RSA private-key components at a width read at run time (i686)

`KeyCheck`'s checks without a copy per width: the arrays, header words and
schedule are `KeyCheck`'s, every operation `KeyRt`'s, with the width from
the modulus's length `n_len` (argument 1) and the working space `scratch`
(argument 16 for the full key, 14 for the CRT key). Inside a call every stack
argument is one slot further (`k = 1`): the word steps' pieces that the full
key's checks repeat are functions it calls.
-/

@[expose] public section
namespace VG.Impl.Rsa.X86.KeyCheckRt
open VG VG.X86 VG.Impl.Mont.X86 VG.Impl.Bignum.X86 VG.Impl.Rsa.X86.Keys VG.Impl.Rsa.X86.KeyRt
open VG.Impl.Rsa.X86.KeyCheck (sF sMask aZ aOne aN aE aP aQ aDP aDQ aQI aD aM1 aM2 aVQ aVR aVD aVT aY aX aA aT aW
  nArr acc inputs scratchArg qLenArg entry failure)

/-- `n_len` and `scratch`, `k` slots further inside `k` calls. -/
def lay (full : Bool) (k : Nat := 0) : Lay := { len := 1 + k, ws := scratchArg full + k }

variable (full : Bool)

def ltA (a b : Nat) (k : Nat := 0) : List (Prog isa) :=
  [sub3 (lay full k) aW a b, .block [.store (sc sF) .ebx], .block acc]

def eqA (a b : Nat) (k : Nat := 0) : List (Prog isa) := [eqS (lay full k) sF a b aW, .block acc]

def divSet (a d : Nat) : List (Prog isa) := [copy (lay full) aVQ a, copy (lay full) aVD d]

def division (k : Nat := 0) : Prog isa := KeyRt.div (lay full k) aVQ aVR aVD aVT VG.Impl.Rsa.X86.Chain.loop

/-! ## The three product checks, in one loop

`esi` holds the check's index `i` (3: `dP`, 2: `dQ`, 1: `qInv`) in its low half and, during the
product, its steps in its high half, so that one copy of the product serves the three. -/

/-- `esi`'s high half counts the steps of `mulModHi`. -/
def stepUnit : Nat := 0x10000

/-- `mulTail`, counting down `esi`'s high half. -/
def mulTailHi (y : Nat) : Prog isa :=
  seqs [.block [.mov .ebx (.imm 0)], half (lay full) y,
    .block [.alu .sub .esi (.imm (BitVec.ofNat 32 stepUnit)), .alu .cmp .esi (.imm (BitVec.ofNat 32 stepUnit))]]

def mulModStepHi (z y x a m t : Nat) : Prog isa :=
  seqs [mulHead (lay full) z y x t, seqs (addMod (lay full) a a t m z (t + 1)),
    seqs (addMod (lay full) x x x m z (t + 1)), mulTailHi full y]

/-- `mulMod`, for the steps in `esi`'s high half: the index in its low half is kept. -/
def mulModHi (z y x a m t : Nat) : Prog isa := .loop (mulModStepHi full z y x a m t) .ae

/-- `esi`'s high half `33`, `e`'s bits. -/
def cnt33Hi : List Instr := [.alu .add .esi (.imm (BitVec.ofNat 32 (33 * stepUnit)))]

/-- `esi`'s high half `8 q_len`, the bits of `q`'s bytes: `q_len` rotated right by 13, which for
`q_len < 2^13` is `2^19 q_len`. -/
def qBitsHi : List Instr :=
  [.mov .eax (.mem (PublicFn.argument (qLenArg full))), .shift .ror .eax 13, .alu .add .esi (.reg .eax)]

/-- Check `i`'s multiplier, multiplicand and modulus into `aY`, `aX` and `aVD`, and its steps. -/
def operands (y x m : Nat) (cnt : List Instr) : Prog isa :=
  seqs [copy (lay full) aY y, copy (lay full) aX x, copy (lay full) aVD m, .block cnt]

def choose : Prog isa :=
  .seq (.block [.alu .cmp .esi (.imm 3)]) (.ite .e (operands full aE aDP aM1 cnt33Hi)
    (.seq (.block [.alu .cmp .esi (.imm 2)]) (.ite .e (operands full aE aDQ aM2 cnt33Hi)
      (operands full aQ aQI aP (qBitsHi full)))))

/-- Check `i`: `[x] < [m]` and `[y] [x] ≡ 1 (mod [m])`. -/
def productCheck : Prog isa := seqs ([choose full] ++ ltA full aX aVD ++
  [copy (lay full) aA aZ, mulModHi full aZ aY aX aA aVD aT] ++ eqA full aA aOne ++
  [.block [.alu .sub .esi (.imm 1), .alu .cmp .esi (.imm 0)]])

def products : Prog isa := .seq (.block [.mov .esi (.imm 3)]) (.loop (productCheck full) .ne)

/-- The cdecl argument holding `p`'s length in bytes. -/
def pLenArg (k : Nat := 0) : Nat := (if full then 7 else 5) + k

/-- The header word holding the guard (`WordModRt.balanced`), which the word steps need. -/
def sG : Nat := 144

/-- `[m] = [x] mod [m']` by word steps, `m'` of `p`'s length (under the guard, `q`'s too). -/
def wordMod (x r m : Nat) (top : Option Nat := none) (k : Nat := 0) : Prog isa :=
  WordModRt.wordMod (lay full k) (pLenArg full k) x r m aT top

/-- `[x] < [m]` and `e [x] ≡ 1 (mod [m])`: the product `e x` (`e`'s two words) by word steps, over
its `W' + 2` words (`x < m`, of `p`'s length). -/
def eWord (x m : Nat) (k : Nat := 0) : List (Prog isa) :=
  ltA full x m k ++ [WordModRt.mulShort (lay full k) aY x aE, wordMod full aY aA m (some 2) k] ++ eqA full aA aOne k

/-- `qInv < p` and `q qInv mod p = 1`: the product `q qInv`, over the primes' `w / 2` words (the
guard's), reduced by word steps into `aA` from its `w` words in `aY`. -/
def qInvWord : List (Prog isa) := ltA full aQI aP ++
  [WordModRt.mulHalf (lay full) aY aQ aQI, wordMod full aY aA aP] ++ eqA full aA aOne

/-- The three product checks by word steps, under the guard. -/
def wordProducts : Prog isa := seqs (eWord full aDP aM1 ++ eWord full aDQ aM2 ++ qInvWord full)

/-- `p q = n`: the product (`2 w` words in `aVQ` and `aVR`, over the primes' `w / 2` words where the
guard holds) compared with `n`. -/
def start : Prog isa :=
  seqs [.block (setOne (lay full) aOne), .block (bitOf (lay full) sMask aP),
    .block (WordModRt.balanced (lay full) 1 (pLenArg full) (qLenArg full) aN sG),
    WordModRt.ifBalanced sG (WordModRt.mulHalf (lay full) aVQ aP aQ) (WordModRt.mulWide (lay full) aVQ aP aQ),
    WordModRt.eqWide (lay full) sF aVQ aN, .block acc]

/-- `p - 1` and `q - 1`, the guard, then `word` under the guard, else `other`. -/
def crtChecks (word other : Prog isa) : Prog isa := seqs (
  [copy (lay full) aM1 aP, .block (clrLow (lay full) aM1), copy (lay full) aM2 aQ, .block (clrLow (lay full) aM2),
    .block (WordModRt.balanced (lay full) 1 (pLenArg full) (qLenArg full) aN sG),
    WordModRt.ifBalanced sG word other])

/-- The three product checks: by word steps under the guard, else bit by bit. -/
def crtBody : Prog isa := seqs [start full, crtChecks full (wordProducts full) (products full)]

def dChecks1 : Prog isa := seqs (ltA full aD aN ++ divSet full aD aM1)
def dChecks2 : Prog isa := seqs (eqA full aVR aDP ++ divSet full aD aM2)
def dChecks3 : Prog isa := seqs (eqA full aVR aDQ)

/-! ## The full key's repeated pieces, as calls

Each runs on copies of its operands in `aVQ` and `aVT`, which the checks around it do not keep. -/

/-- `eWord x m` on copies of `x` and `m`, as a call of `vg_rsa_check_key_eword`. -/
def eCall (x m : Nat) : List (Prog isa) :=
  [copy (lay full) aVQ x, copy (lay full) aVT m, .call "vg_rsa_check_key_eword" (seqs (eWord full aVQ aVT 1))]

/-- `[aVR] = [aD] mod [aVT]` by word steps, compared with `[aVQ]`, inside a call. -/
def dWord : Prog isa := seqs ([wordMod full aD aVR aVT none 1] ++ eqA full aVR aVQ 1)

/-- `d mod [m] = [x]`, on copies of `m` and `x`, as a call of `vg_rsa_check_key_dword`. -/
def dCall (x m : Nat) : List (Prog isa) :=
  [copy (lay full) aVT m, copy (lay full) aVQ x, .call "vg_rsa_check_key_dword" (dWord full)]

/-- The division, as a call of `vg_rsa_check_key_div`. -/
def divCall : Prog isa := .call "vg_rsa_check_key_div" (division full 1)

/-- `wordProducts`, its checks of `dP` and `dQ` as calls. -/
def wordCalls : Prog isa := seqs (eCall full aDP aM1 ++ eCall full aDQ aM2 ++ qInvWord full)

/-- `d < n`, then `d mod (p - 1) = dP` and `d mod (q - 1) = dQ` by word steps, as calls. -/
def dWords : Prog isa := seqs (ltA full aD aN ++ dCall full aDP aM1 ++ dCall full aDQ aM2)

/-- The same by `KeyRt.div`, as calls. -/
def dBits : Prog isa := seqs [dChecks1 full, divCall full, dChecks2 full, divCall full, dChecks3 full]

/-- The product checks then those of `d`, by word steps under the guard (read once), else bit
by bit. -/
def keyBody : Prog isa := seqs [start full,
  crtChecks full (seqs [wordCalls full, dWords full]) (seqs [products full, dBits full])]

def loadInputs : List (Nat × Nat) → Prog isa
  | [] => .block []
  | (i, j) :: rest => .seq (load (lay full) (2 * i) j) (loadInputs rest)

def loads : Prog isa := .seq (zeroArrays (lay full) nArr) (loadInputs full (inputs full))

def sized : Prog isa := seqs [loads full,
  (if full then keyBody full else crtBody full), .block [.mov .eax (.mem (sc sMask))]]

def checkExponent : Prog isa :=
  .seq (.seq (.block (CrtValues.inputArgs 2)) exponentCheck)
    (.seq (.block [.alu .cmp .eax (.imm 0)]) (.ite .e failure (sized full)))

def body : Prog isa :=
  .seq (.seq (.block (CrtValues.inputArgs 0)) (.block modulusCheck))
    (.ite .e (checkExponent full) failure)

def code : Prog isa := .seq (.block (entry full)) (.seq (body full) (.block PublicFn.restore))

end VG.Impl.Rsa.X86.KeyCheckRt
