module

public import VerifiedGarbage.Impl.Rsa.X86_64.Keys
public import VerifiedGarbage.Impl.Rsa.X86_64.RecoverDet
public import VerifiedGarbage.Impl.Rsa.X86_64.CheckKey

/-!
# RSA's key functions on x86-64 as emitted: their repeated pieces as calls

`vg_rsa_crt_values`, `vg_rsa_recover_primes_det` and `vg_rsa_check_key` run
the code of `Keys.CrtValues.code`, `Keys.RecoverDet.code` and
`CheckKey.code`, with the pieces they run more than once, or share, by calls
of one function each. Inlined, each is its code up to how its sequences nest
(`Code.nf`), which its proof joins to the code as proven.

A piece is a run of the pieces of a list (`outlineAt`), the word loop that
ends a piece (`callTail`), or a piece the code names.
-/

@[expose] public section

namespace VG.Impl.Rsa.X86_64.KeyCalls

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public VG.Impl.Rsa.X86_64
open VG.Impl.Rsa.X86_64.Keys

/-! ## Calls of pieces -/

/-- The `n` pieces of `l` from its piece `i` on, as a call of `name`. -/
def outlineAt (name : String) (i n : Nat) (l : List (Prog isa)) : List (Prog isa) :=
  l.take i ++ [.call name (seqs ((l.drop i).take n))] ++ l.drop (i + n)

/-- The second half of a sequence, the word loop of a piece, as a call of `name`. -/
def callTail (name : String) : Prog isa → Prog isa
  | .seq a b => .seq a (.call name b)
  | c => c

/-! ## The inverse and the GCD -/

namespace Inv

open VG.Impl.Rsa.X86_64.Keys.Inv

/-- The start of the batches, once the operands are loaded: `g`, `(a, b) = (0, 1)` and `setup`
(where `vg_rsa_inverse` starts). -/
def start : Prog isa :=
  .call "vg_rsa_inverse_start" (seqs (gInit .call ++ [.block (setOneI aB), .block setup]))

/-- A batch's row of `(f, g)`. -/
def fgRowCall : Prog isa := .call "vg_rsa_inverse_fg_row" (seqs fgRow)

/-- `batch`, its divsteps and its row of `(f, g)` by calls. -/
def batchC : Prog isa := seqs ([divsCall, fgRowCall] ++ abRow ++ [.block [.alu .sub .rsi (.imm 1)]])

/-- `batchG`, its divsteps and its row of `(f, g)` by calls. -/
def batchGC : Prog isa := seqs [divsCall, fgRowCall, .block [.alu .sub .rsi (.imm 1)]]

/-- `|f|` into the cleared `aA`: the seven pieces that `finishS` and `finishG` share. -/
def absName : String := "vg_rsa_inverse_abs"

/-- `[t] := [t] - m` if that does not borrow (`csubT`). -/
def csubName : String := "vg_rsa_inverse_csub"

/-- `finishS`, its two `csubT` and its `|f|` by calls. -/
def finishSC (iV iX₂ : Nat) : List (Prog isa) :=
  outlineAt absName 10 7 (outlineAt csubName 9 3 (outlineAt csubName 4 3 (finishS iV iX₂ .call)))

/-- `finishG`, its `|f|` by a call. -/
def finishGC (iV : Nat) : List (Prog isa) := outlineAt absName 1 7 (finishG iV .call)

end Inv

/-! ## `vg_rsa_crt_values` -/

namespace CrtValues

open VG.Impl.Rsa.X86_64.Keys.CrtValues

/-- The operands' load of either inverse (`Inv.load aQ aP`). -/
def load (iU iM : Nat) : Prog isa := .call "vg_rsa_crt_inverse_load" (seqs (Keys.Inv.load iU iM .call))

/-- `inverseCall`, its load by a call. -/
def inverseC (iU iV iX₂ iM : Nat) : Prog isa :=
  seqs [load iU iM, .call "vg_rsa_inverse" (Keys.Inv.rest iV iX₂ .call)]

/-- `inverseNS`, its load, start, batches' rows of `(f, g)` and end by calls. -/
def inverseSC (iU iV iX₂ iM : Nat) : Prog isa :=
  seqs ([load iU iM, KeyCalls.Inv.start, .loop KeyCalls.Inv.batchC .ne] ++ KeyCalls.Inv.finishSC iV iX₂)

/-- `WordDivide.code none` after the divisor's normalization. -/
def wordDivide : Prog isa :=
  .call "vg_rsa_word_divide" (.seq (.call "vg_rsa_normalize" (.block WordDivide.normalize)) (WordDivide.code none .call))

/-- `divisor j`, its pieces after `[aC] := [j]` by a call. -/
def divisorC (j : Nat) : List (Prog isa) := outlineAt "vg_rsa_crt_divisor" 2 3 (divisor j .call)

/-- `wordChoice`, its divisor's end and its word division by calls. -/
def wordChoiceC (j : Nat) : Prog isa :=
  .seq (.block wordGuardHead) (.seq (.call "vg_rsa_word_guard" (.block wordGuardTail))
    (.ite .e (.seq (seqs (divisorC j)) wordDivide) (seqs (divisorC j ++ [divmod aU aV aC aT .call]))))

/-- `main`, with the pieces above by calls. -/
def mainC : Prog isa := seqs ([
  .block Keys.CrtValues.head] ++ loadA aN sN sK .call ++ loadA aP sP sPl .call ++ loadA aQ sQ sQl .call ++ loadA aD sD sDl .call ++
  pqCheck ++ invPart inverseC inverseSC .call ++
  [wordChoiceC aP, zeroA aX₁ .call, copyA aX₁ aV .call, wordChoiceC aQ] ++
  storeA aX₂ sQi sPl sMask .call ++ storeA aX₁ sDp sPl sMask .call ++ storeA aV sDq sQl sMask .call ++
  [.block retMask])

/-- `vg_rsa_crt_values` as emitted. -/
def codeCall : Prog isa :=
  .seq (.block (CrtValues.entry ++ ([.mov .rdx (.mem (hdr sN)), .mov .rcx (.mem (hdr sK))] : List Instr) ++ invalid))
    (.ite .ne CrtValues.fail mainC)

end CrtValues

/-! ## `vg_rsa_recover_primes_det` -/

namespace RecoverDet

open VG.Impl.Rsa.X86_64.Keys.RecoverDet
open VG.Impl.Rsa.X86_64.Keys.Recover (sP sQ sD sDl aE aD aM)

/-- `subA`, its loop a call. -/
def subAC (t a b : Nat) : Prog isa := callTail "vg_rsa_sub_words" (subA t a b)

/-- `addA`, its loop a call. -/
def addAC (o a b : Nat) : Prog isa := callTail "vg_rsa_addm_words" (addA o a b)

/-- `Recover.prod`, its zeroings by calls, by a call. -/
def prodC : Prog isa := .call "vg_rsa_recover_prod" (seqs ([zeroA aM .call, zeroA (aM + 1) .call] ++ Recover.prod.drop 2))

/-- `width wide` by a call. -/
def widthC (wide : Bool) : Prog isa :=
  .call (if wide then "vg_rsa_recover_wide" else "vg_rsa_recover_narrow") (.block (width wide))

def deMinusC : List (Prog isa) := [zeroA 1 .call, .block (setOneA 1),
  subAC 2 5 1, .block CrtValues.andZero, subAC 3 2 1, .block CrtValues.andZero]

def twosInitC : List (Prog isa) := [zeroA 6 .call, copyA 6 4 .call, zeroA 7 .call, subAC 7 0 2, zeroA 12 .call, zeroA 13 .call]

def divAC : List (Prog isa) := [.block setEl, copyA 8 6 .call, copyA 9 2 .call, prodC,
  .block (clzTop 0), zeroA 8 .call, shlZ 0 8 .call, zeroA 9 .call, shlZ 10 9 .call] ++ qDiv 3 .call ++
  [zeroA 6 .call, shrZ 12 6 .call, subAC 14 11 0, .block andNz, copyA 7 11 .call]

def normDNC : List (Prog isa) :=
  wordStages.map (stageD · .call) ++ [.block (clzTop 2), zeroA 8 .call, shlZ 2 8 .call, zeroA 9 .call, shlZ 5 9 .call,
   .block (ws ++ base 8 .r10 ++ hOf ++ [.mov .rax (.mem (ix .r10 .r12 (-8))), .movImm64 .rdx 9223372036854775808,
    .alu .or .rax (.reg .rdx), .store (ix .r10 .r12 (-8)) .rax])]

def divBC : List (Prog isa) :=
  [zeroA 5 .call, subAC 5 0 6, zeroA 2 .call, addAC 2 7 1] ++ normDNC ++ qDiv 1 .call ++
  [zeroA 3 .call] ++ eqA 12 3 .call ++ [.block CrtValues.andZero, zeroA 4 .call, addAC 4 11 1]

def prodBC : List (Prog isa) := [zeroA aM .call, zeroA (aM + 1) .call] ++ prodB.drop 2

def minus4nC : List (Prog isa) := [copyA 8 4 .call, copyA 9 4 .call] ++ prodBC ++
  [shlA false 0 [.alu32 .xor .rbp (.reg .rbp)], shlA false 0 [.alu32 .xor .rbp (.reg .rbp)],
    subAC 12 10 0, .block CrtValues.andZero, subAC 13 12 1, .block CrtValues.andZero, copyA 7 12 .call]

def firstXC : List (Prog isa) := [zeroA sqD .call, zeroA sqS .call, zeroA sqU .call] ++ (firstX .call).drop 3

/-- A correction of the root's step, by a call. -/
def fixC : Prog isa := .call "vg_rsa_recover_fix" fixX

def stepXC : Prog isa := seqs [.block estX, mulSubX, .block toE, fixC, fixC, fixC, .block updX, .block countNext]

def sqrtC : List (Prog isa) := normX .call ++ firstXC ++
  [.block (ws ++ hOf ++ ([.alu .sub .r12 (.imm 1), .store (hdr sCt) .r12] : List Instr)), .loop stepXC .ne] ++ finishX .call

def factorsC : List (Prog isa) := [zeroA 10 .call, addAC 10 8 4, shrA 10, zeroA 11 .call, subAC 11 8 4, shrA 11] ++
  storeA 10 sP sK sMask .call ++ storeA 11 sQ sK sMask .call ++ [.block retMask]

/-- The GCD, `gcdW 6 12 7`, its start, batches' rows of `(f, g)` and end by calls. -/
def gcdC : Prog isa :=
  .seq (.block (ws ++ ([.mov .r13 (.reg .r12)] : List Instr)))
    (seqs (Keys.Inv.load 6 7 .call ++ [KeyCalls.Inv.start, .loop KeyCalls.Inv.batchGC .ne] ++ KeyCalls.Inv.finishGC 12))

/-- `main`, with the pieces above by calls. -/
def mainC : Prog isa := seqs ([.block Keys.RecoverDet.head] ++ loadA aN sN sK .call ++ [zeroA 1 .call] ++ loadA aE sE sElen .call ++
  loadA aD sD sDl .call ++ [prodC, widthC true] ++ deMinusC ++
  [widthC false] ++ twosInitC ++ twos .call ++ [gcdC] ++
  [widthC true] ++ divAC ++ divBC ++ minus4nC ++ sqrtC ++ [widthC false] ++ factorsC)

/-- `vg_rsa_recover_primes_det` as emitted. -/
def codeCall : Prog isa :=
  .seq (.block (Recover.entry ++ ([.mov .rdx (.mem (hdr sN)), .mov .rcx (.mem (hdr sK))] : List Instr) ++ invalid))
    (.ite .ne Recover.fail mainC)

end RecoverDet

/-! ## `vg_rsa_check_key` -/

namespace CheckKey

open VG.Impl.Rsa.X86_64.CheckKey

/-- `q` loaded and `p q`, of `p` loaded. -/
def pq : List (Prog isa) := [.call "vg_rsa_check_pq" (seqs (loadNum aR sQ sQlen .call ++ mulPQ .call))]

/-- `wordMod`'s checks once `dX` is loaded: `dX < X - 1`, `d mod (X - 1) = dX` and
`e dX mod (X - 1) = 1`. -/
def wordModTail : Prog isa :=
  .call "vg_rsa_check_word_mod" (seqs (ltMask aX aM .call ++ wordRem .call ++ mulE .call ++ remOne (some 1) .call))

def wordModC (sX sXlen sDX : Nat) : List (Prog isa) :=
  loadNum aM sX sXlen .call ++ decM .call ++ loadNum aX sDX sXlen .call ++ [wordModTail]

def wordQInvC : List (Prog isa) :=
  loadNum aM sP sPlen .call ++ loadNum aX sQI sPlen .call ++ ltMask aX aM .call ++ pq ++
  [Keys.copyA WordDivide.aD aAcc .call, Keys.copyA WordDivide.aM aM .call, KeyCalls.CrtValues.wordDivide] ++
  Keys.eqA WordDivide.aR aOne .call ++ [.block Keys.CrtValues.andZero]

def wordChecksC : List (Prog isa) := wordModC sP sPlen sDP ++ wordModC sQ sQlen sDQ ++ wordQInvC

/-- `reduceTop sl top ++ eqOne`, its pieces after `[aR]`'s top words are copied in by a call. -/
def reduceOne (sl : Nat) (top : List Instr) : List (Prog isa) :=
  outlineAt "vg_rsa_check_reduce_one" 2 6 (CheckCrtKey.reduceTop sl top .call ++ eqOne .call)

def modChecksC (sX sXlen sDX sYlen : Nat) : List (Prog isa) :=
  loadNum aM sX sXlen .call ++ decM .call ++
  loadNum aX sDX sXlen .call ++ ltMask aX aM .call ++
  loadNum aX sD sDlen .call ++ mulEWide .call ++ reduceOne sXlen (topD sYlen) ++
  loadNum aX sDX sXlen .call ++ mulE .call ++ reduceOne sXlen CheckCrtKey.topE

def bitChecksC : List (Prog isa) :=
  modChecksC sP sPlen sDP sQlen ++ modChecksC sQ sQlen sDQ sPlen ++
  loadNum aM sP sPlen .call ++ loadNum aX sQI sPlen .call ++ ltMask aX aM .call ++
  pq ++ reduceOne sPlen CheckCrtKey.topQ

def mainC : Prog isa := seqs (
  [.block head, .call "vg_rsa_load_be" loadBE,
    .block [.mov32 .rdx (.imm 1), .alu32 .xor .rcx (.reg .rcx)], setWord aOne .rcx, .block maskInit] ++
  loadNum aX sD sDlen .call ++ ltMask aX aN .call ++
  loadNum aX sP sPlen .call ++ pq ++ Crt.eqCheck ++
  [.seq (.block guard) (.ite .e (seqs wordChecksC) (seqs bitChecksC)),
    .block (([.mov .rax (.mem (hdr sMask)), .alu .and .rax (.imm 1)] : List Instr) ++ exit)])

/-- `vg_rsa_check_key` as emitted. -/
def codeCall : Prog isa := seqs [
  .block CheckKey.entry,
  Checked.expCheck,
  .ite .ne (.block CheckKey.fail)
    (seqs [.block (([.store (hdr sEv) .r11, .mov .rdx (.mem (hdr sN)), .mov .rcx (.mem (hdr sK))] : List Instr) ++ invalid),
      .ite .ne (.block CheckKey.fail) mainC])]

end CheckKey

end VG.Impl.Rsa.X86_64.KeyCalls
