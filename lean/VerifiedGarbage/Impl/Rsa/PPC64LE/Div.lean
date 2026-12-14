module

public import VerifiedGarbage.Impl.Rsa.PPC64LE.KeyWs

/-!
# Fixed-iteration division for the RSA key operations on PPC64LE

`div q r d t`: `32 w` steps of bit-serial division (`Proof/Rsa/KeyMath.lean`'s
`divStep`) of the dividend in array `q` (`w` digits) by the divisor in array
`d` (`w` digits and an extra digit 0), the remainder in array `r` (`w + 1`
digits) and array `t` a temporary (`w + 1` digits). Each step shifts the
quotient and the remainder left by one bit together, the quotient's top bit
into the remainder, computes `[t] := [r] - [d]` and, if it did not borrow,
keeps it as the remainder (a masked selection) and sets the quotient's new
low bit. The quotient ends in array `q` and the remainder in `r`; a divisor
of 0 still runs the same steps.

The steps count down in `r4`, and the new quotient bit is in `r10`; every
address is computed from the working space's base (`ptr`), so the addresses
and branches depend only on `w` and the base.

`divN q r d t` is the same division for a divisor below `2^(32 wd)`, with
`wd` in `r12`, even and at most `w`: the remainder, the divisor and the
temporary are shifted, subtracted and selected over their `wd + 1` low
digits (`wd / 2` words and a digit), as the remainder stays below twice the
divisor; the quotient is still shifted over its `w` digits. `divP` takes `wd`
from the divisor's length in bytes, and divides by `div` when it is above
`w`. The addresses and branches depend only on `w`, the length and the base.
-/

@[expose] public section

namespace VG.Impl.Rsa.PPC64LE.Div

open VG.PPC64LE VG.Impl.Rsa.PPC64LE.Keys

/-- One digit of a left shift at `r5`, the carry in and out in `r9`. -/
def shlBody : List Instr :=
  [.load .w .r0 .r5 0, .lsl .r3 .r0 1, .logic .or .r3 .r3 .r9, .store .w .r3 .r5 0,
    .lsr .d .r9 .r0 31, .addi .r5 .r5 4]

/-- One word of a left shift at `r5`, the carry in and out in `r9`. -/
def shlWBody : List Instr :=
  [.load .d .r0 .r5 0, .lsl .r3 .r0 1, .logic .or .r3 .r3 .r9, .store .d .r3 .r5 0,
    .lsr .d .r9 .r0 63, .addi .r5 .r5 8]

/-- The quotient (`w` digits) and the remainder (`w + 1`) shifted left
together: `w / 2` words each, and the remainder's top digit. -/
def shift (q r : Nat) : Prog isa :=
  .seq (.block (ptr .r5 q ++ [.li .r9 0]))
    (.seq (evenW (.seq (.block [.lsr .d .r8 .r29 1]) (countLoop .r8 shlWBody))
        (.seq (.block [.addi .r8 .r29 0]) (countLoop .r8 shlBody)))
      (.seq (.block (ptr .r5 r))
        (evenW (.seq (.block [.lsr .d .r8 .r29 1]) (.seq (countLoop .r8 shlWBody) (.block shlBody)))
          (.seq (.block [.addi .r8 .r29 1]) (countLoop .r8 shlBody)))))

/-- `[t] := [r] - [d]` over `w + 1` digits, the borrow in `r9`: `w / 2`
words with the carry bit, then the top digit, whose difference in 64 bits
has the borrow in its sign bit. -/
def subtract (r d t : Nat) : Prog isa :=
  .seq (.block (ptr .r5 t ++ ptr .r6 r ++ ptr .r7 d))
    (evenW (.seq (.block [.lsr .d .r8 .r29 1, .subc .r0 .r8 .r8]) (.seq (countLoop .r8 subWBody)
        (.block [.load .w .r0 .r6 0, .load .w .r3 .r7 0, .sube .r0 .r0 .r3, .store .w .r0 .r5 0,
          .lsr .d .r9 .r0 63])))
      (.seq (.block [.addi .r8 .r29 1, .li .r9 0]) (countLoop .r8 subBody)))

/-- The new quotient bit `1 - borrow` into `r10`, and the mask `0 - r10`
into `r9`. -/
def bit : List Instr := [.li .r10 1, .logic .xor .r10 .r10 .r9, .li .r0 0, .sub .r9 .r0 .r10]

/-- The top digit of `mask ? [t] : [r]` into `[r]`. -/
def selTop : List Instr :=
  [.load .w .r0 .r6 0, .load .w .r3 .r7 0, .logic .xor .r3 .r3 .r0, .logic .and .r3 .r3 .r9,
    .logic .xor .r3 .r3 .r0, .store .w .r3 .r5 0]

/-- `[r] := mask ? [t] : [r]` over `w + 1` digits: `w / 2` words and the top
digit for an even `w`, else digits. -/
def keep (r t : Nat) : Prog isa :=
  .seq (.block (ptr .r5 r ++ ptr .r6 r ++ ptr .r7 t))
    (evenW (.seq (.block [.lsr .d .r8 .r29 1]) (.seq (countLoop .r8 selWBody) (.block selTop)))
      (.seq (.block [.addi .r8 .r29 1]) (countLoop .r8 selBody)))

/-- The quotient bit or'ed into the quotient's low digit, and one step less. -/
def setBit (q : Nat) : List Instr :=
  ptr .r5 q ++ [.load .w .r0 .r5 0, .logic .or .r0 .r0 .r10, .store .w .r0 .r5 0, .subi .r4 .r4 1]

/-- One step. -/
def step (q r d t : Nat) : Prog isa :=
  .seq (shift q r) (.seq (subtract r d t) (.seq (.block bit) (.seq (keep r t) (.block (setBit q)))))

/-- The remainder zeroed, and `32 w` steps to count. -/
def init (r : Nat) : Prog isa :=
  .seq (.block (ptr .r5 r ++ [.addi .r8 .r29 1, .li .r0 0]))
    (.seq (countLoop .r8 [.store .w .r0 .r5 0, .addi .r5 .r5 4]) (.block [.lsl .r4 .r29 5]))

/-- `32 w` division steps of `[q]` by `[d]`: the quotient in `[q]` and the
remainder in `[r]`. -/
def div (q r d t : Nat) : Prog isa := .seq (init r) (.loop (step q r d t) (.nonzero .d .r4))

/-! ## At the divisor's width -/

/-- The remainder's `wd + 1` low digits (`wd = r12`, even) shifted left, the
carry in and out in `r9`: `wd / 2` words, then a digit. -/
def shiftR (r : Nat) : Prog isa :=
  .seq (.block (ptr .r5 r ++ [.lsr .d .r8 .r12 1])) (.seq (countLoop .r8 shlWBody) (.block shlBody))

/-- The quotient (`w` digits) and the remainder's `wd + 1` low digits
shifted left together. -/
def shiftN (q r : Nat) : Prog isa :=
  .seq (.block (ptr .r5 q ++ [.li .r9 0]))
    (.seq (evenW (.seq (.block [.lsr .d .r8 .r29 1]) (countLoop .r8 shlWBody))
        (.seq (.block [.addi .r8 .r29 0]) (countLoop .r8 shlBody)))
      (shiftR r))

/-- `[t] := [r] - [d]` over `wd + 1` digits, the borrow in `r9`. -/
def subtractN (r d t : Nat) : Prog isa :=
  .seq (.block (ptr .r5 t ++ ptr .r6 r ++ ptr .r7 d))
    (.seq (.block [.lsr .d .r8 .r12 1, .subc .r0 .r8 .r8]) (.seq (countLoop .r8 subWBody)
      (.block [.load .w .r0 .r6 0, .load .w .r3 .r7 0, .sube .r0 .r0 .r3, .store .w .r0 .r5 0,
        .lsr .d .r9 .r0 63])))

/-- `[r] := mask ? [t] : [r]` over `wd + 1` digits. -/
def keepN (r t : Nat) : Prog isa :=
  .seq (.block (ptr .r5 r ++ ptr .r6 r ++ ptr .r7 t))
    (.seq (.block [.lsr .d .r8 .r12 1]) (.seq (countLoop .r8 selWBody) (.block selTop)))

/-- One step at the divisor's width. -/
def stepN (q r d t : Nat) : Prog isa :=
  .seq (shiftN q r) (.seq (subtractN r d t) (.seq (.block bit) (.seq (keepN r t) (.block (setBit q)))))

/-- `32 w` division steps of `[q]` by `[d]` at the divisor's width `wd`. -/
def divN (q r d t : Nat) : Prog isa := .seq (init r) (.loop (stepN q r d t) (.nonzero .d .r4))

/-- `wd := 2 ⌈len / 8⌉` into `r12`, from the divisor's length `len` in bytes
in `r12`, and `r0 := 1` if `wd > w`, else 0. -/
def setWd : List Instr :=
  [.addi .r12 .r12 7, .lsr .d .r12 .r12 3, .lsl .r12 .r12 1, .sub .r0 .r29 .r12, .lsr .d .r0 .r0 63]

/-- The division of `[q]` by `[d]`, a divisor of `len` bytes (`len` in
`r12`): at its width (`divN`) if that is at most `w`, else `div`. -/
def divP (q r d t : Nat) : Prog isa :=
  .seq (.block setWd) (.ite (.zero .d .r0) (divN q r d t) (div q r d t))

/-! ## As functions

The divisions as internal functions, one copy for every caller: on arrays
0–3 of a base `r31` that the caller moves up to its quotient's array `j`
(whose remainder, divisor and temporary are `j + 1`, `j + 2` and `j + 3`)
and back. The caller keeps the link register in the first doubleword of its
array `L`, which neither division writes (a call may change `r0`, `r11` and
`r12`, and the divisions change every other volatile register they could use). -/

/-- `vg_rsa_key_div`: `div` on arrays 0–3. -/
def divFn : Prog isa := div 0 1 2 3

/-- `vg_rsa_key_div_n`: `divN` on arrays 0–3, the divisor's width `wd` (which a call
may not keep in `r12`) from `r6`. -/
def divNFn : Prog isa := .seq (.block [.addi .r12 .r6 0]) (divN 0 1 2 3)

/-- A call of `name`, whose code is `body`, with `r31` moved up by `j` arrays
around it (through `r0`) and the link register kept in array `L` (through
`r0` and `r5`). -/
def callAt (name : String) (body : Prog isa) (j L : Nat) : Prog isa :=
  .seq (.block (.mflr .r0 :: ptr .r5 L ++ [.store .d .r0 .r5 0, .li .r0 j, .mul .r0 .r0 .r30, .add .r31 .r31 .r0])) <|
  .seq (.call name body)
    (.block ([.li .r0 j, .mul .r0 .r0 .r30, .sub .r31 .r31 .r0] ++ ptr .r5 L ++ [.load .d .r0 .r5 0, .mtlr .r0]))

/-- `div j (j + 1) (j + 2) (j + 3)`, by a call of `vg_rsa_key_div`, the link register in array `L`. -/
def divCall (j L : Nat) : Prog isa := callAt "vg_rsa_key_div" divFn j L

/-- `divN j (j + 1) (j + 2) (j + 3)`, by a call of `vg_rsa_key_div_n`. -/
def divNCall (j L : Nat) : Prog isa :=
  .seq (.block [.addi .r6 .r12 0]) (callAt "vg_rsa_key_div_n" divNFn j L)

/-- `divP j (j + 1) (j + 2) (j + 3)`, by the calls. -/
def divPCall (j L : Nat) : Prog isa := .seq (.block setWd) (.ite (.zero .d .r0) (divNCall j L) (divCall j L))

end VG.Impl.Rsa.PPC64LE.Div
