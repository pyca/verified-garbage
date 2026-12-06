module

public import VerifiedGarbage.Spec.Sha3
public import VerifiedGarbage.Impl.Sha3.Tables
public import VerifiedGarbage.TCB.PPC64LE.Isa

/-!
# Keccak-f[1600]: PPC64LE implementation

`vg_keccak_f1600(state = r3, scratch = r4)`.

The 25 lanes stay in general registers for the 24 rounds (`lane`): they are
loaded once and stored once. `r4` keeps the scratch pointer, and `r0`,
`r5`, `r6` and `r3` (whose state pointer is saved in the scratch space) are
the temporaries; the other 25 registers, `r2`, `r7`–`r12` and `r14`–`r31`,
hold the lanes.

**A round** (`core`, then `iota`) computes in place:

* θ, in the order that needs the fewest registers: the column parities
  `C[0]`–`C[2]` in `T0`–`T2`; `D[1] = ROTL¹(C[2]) ⊕ C[0]` in `T3`, XORed
  into its column; `C[3]` in `T3`; `D[2] = ROTL¹(C[3]) ⊕ C[1]` in the
  register of `A[3]`, which is first spilled to the scratch space, XORed
  into its column; `C[4]` there; and then `D[4]`, `D[0]` and `D[3]` each in
  place of the `C` that no later `D` needs, each XORed into its column as
  soon as it is computed. `A[3]` comes back, with its `D`, in `T2`.
* ρ and π: each lane, rotated, is written to the register of the lane that
  π moves it to, once that register's lane has been read: one chain of
  `rotrdi` (π is a cycle of the 24 lanes other than `A[0]`), from the
  register of `A[3]`, which θ left free, and ending at `T2`.
* χ, plane by plane: a plane's `¬b (x+1) ∧ b (x+2)` are `andc`s, computed
  into the temporaries, and each XORed into its lane once the lane has been
  read for the others.
* ι: the round constant, whose bits are among bits 0–15, 31 and 63, XORed
  into lane 0 by `xori` and `xoris` of its two low half words, and by an
  XOR with bit 63 alone, stored in the scratch space, if the constant has
  it.

The rounds are unrolled: the round constants are immediates, and the code
needs no loop counter, which would need a register.

`scratch` (512 bytes) is laid out as:

* `[0, 8)`: the lane θ spills;
* `[8, 16)`: the state pointer;
* `[16, 24)`: bit 63 alone, for ι;
* `[32, 184)`: the saved `r2` and `r14`–`r31`;
* `[184, 208)`: lanes 22–24, parked while `r26`–`r31` are restored
  (`storeLanes`).

Every address is a pointer plus a constant, and there is no branch, so only
the pointers can affect timing.
-/

@[expose] public section

namespace VG.Impl.Sha3.PPC64LE

open VG.PPC64LE

/-- The register of lane `i`. -/
def lane (i : Nat) : Reg :=
  [Reg.r2, .r7, .r8, .r9, .r10, .r11, .r12, .r14, .r15, .r16, .r17, .r18, .r19, .r20, .r21, .r22,
    .r23, .r24, .r25, .r26, .r27, .r28, .r29, .r30, .r31].getD i .r2

/-- The temporaries. -/
def T0 : Reg := .r0
def T1 : Reg := .r5
def T2 : Reg := .r6
def T3 : Reg := .r3

/-- Where in the scratch space the spilled lane, the state pointer and bit
63 are. -/
def spillOff : Nat := 0
def ptrOff : Nat := 8
def hiOff : Nat := 16

/-! ## Instructions -/

def xr (d a b : Reg) : Instr := .logic .xor d a b
/-- `d := a ∧ ¬b`. -/
def anc (d a b : Reg) : Instr := .logic .andc d a b
/-- `d` set to `n` rotated left by `0 < k < 64`. -/
def rol (d n : Reg) (k : Nat) : Instr := .rotr .d d n (64 - k)
/-- `d` loaded from, or `r` stored to, scratch offset `off`. -/
def lds (d : Reg) (off : Nat) : Instr := .load .d d .r4 off
def sts (r : Reg) (off : Nat) : Instr := .store .d r .r4 off

/-! ## θ -/

/-- `d = C[x]`, the parity of column `x`. -/
def column (d : Reg) (x : Nat) : List Instr :=
  [xr d (lane x) (lane (x + 5)), xr d d (lane (x + 10)), xr d d (lane (x + 15)), xr d d (lane (x + 20))]

/-- `D[x]` (in `d`) XORed into the lanes `ks`. -/
def addD (d : Reg) (ks : List Nat) : List Instr := ks.map fun k => xr (lane k) (lane k) d

/-- θ. `D[x] = ROTL¹(C[x + 1]) ⊕ C[x - 1]`; the spilled `A[3]` comes back,
with its `D`, in `T2`. -/
def theta : List Instr :=
  column T0 0 ++ column T1 1 ++ column T2 2 ++
  -- D[1] = ROTL¹(C[2]) ⊕ C[0]
  [rol T3 T2 1, xr T3 T3 T0] ++ addD T3 [1, 6, 11, 16, 21] ++
  column T3 3 ++
  -- D[2] = ROTL¹(C[3]) ⊕ C[1], in the register of the spilled A[3]
  [sts (lane 3) spillOff, rol (lane 3) T3 1, xr (lane 3) (lane 3) T1] ++ addD (lane 3) [2, 7, 12, 17, 22] ++
  column (lane 3) 4 ++
  -- D[4] = ROTL¹(C[0]) ⊕ C[3]
  [rol T0 T0 1, xr T0 T0 T3] ++ addD T0 [4, 9, 14, 19, 24] ++
  -- D[0] = ROTL¹(C[1]) ⊕ C[4]
  [rol T1 T1 1, xr T1 T1 (lane 3)] ++ addD T1 [0, 5, 10, 15, 20] ++
  -- D[3] = ROTL¹(C[4]) ⊕ C[2]
  [rol T3 (lane 3) 1, xr T3 T3 T2] ++ addD T3 [8, 13, 18, 23] ++
  -- the spilled lane, with its D
  [lds T2 spillOff, xr T2 T2 T3]

/-! ## ρ and π -/

/-- The lane `B[i] = ROTL^ρ(A[s])` that π moves to `i`, from the register `r`
holding `A[s]`. -/
def rp (i s : Nat) (r : Reg) : Instr := rol (lane i) r (VG.Impl.Sha3.rhoOff s)

/-- ρ and π: one chain, each writing a register after reading its lane,
from the register θ left free (of `A[3]`) to `T2`, which holds that lane. -/
def rhoPi : List Instr :=
  [rp 3 18 (lane 18), rp 18 17 (lane 17), rp 17 11 (lane 11), rp 11 7 (lane 7), rp 7 10 (lane 10),
    rp 10 1 (lane 1), rp 1 6 (lane 6), rp 6 9 (lane 9), rp 9 22 (lane 22), rp 22 14 (lane 14),
    rp 14 20 (lane 20), rp 20 2 (lane 2), rp 2 12 (lane 12), rp 12 13 (lane 13), rp 13 19 (lane 19),
    rp 19 23 (lane 23), rp 23 15 (lane 15), rp 15 4 (lane 4), rp 4 24 (lane 24), rp 24 21 (lane 21),
    rp 21 8 (lane 8), rp 8 16 (lane 16), rp 16 5 (lane 5), rp 5 3 T2]

/-! ## χ -/

/-- χ on plane `y`, whose lanes are `b x = A[x + 5y]`: lane `x` of the output
is `b x ⊕ (¬b (x+1) ∧ b (x+2))`, an `andc`. The terms of lanes 3 and 4,
which read `b 0` and `b 1`, are computed first. -/
def chi (y : Nat) : List Instr :=
  let b := fun x => lane (5 * y + x)
  [anc T0 (b 0) (b 4), anc T1 (b 1) (b 0),
    anc T2 (b 2) (b 1), xr (b 0) (b 0) T2,
    anc T2 (b 3) (b 2), xr (b 1) (b 1) T2,
    anc T2 (b 4) (b 3), xr (b 2) (b 2) T2,
    xr (b 3) (b 3) T0, xr (b 4) (b 4) T1]

/-- A round up to ι. -/
def core : List Instr := theta ++ rhoPi ++ chi 0 ++ chi 1 ++ chi 2 ++ chi 3 ++ chi 4

/-! ## ι, the rounds, and the prologue and epilogue -/

/-- ι in round `r`: lane 0 XORed with its round constant's low half word,
its next half word if it is not zero, and bit 63, loaded into `T0`, if the
constant has it. -/
def iota (r : Nat) : List Instr :=
  let c := Spec.Sha3.RC r
  .xori (lane 0) (lane 0) (c.extractLsb' 0 16) ::
  ((if c.extractLsb' 16 16 = 0 then [] else [.xoris (lane 0) (lane 0) (c.extractLsb' 16 16)]) ++
    if c.getLsbD 63 then [lds T0 hiOff, xr (lane 0) (lane 0) T0] else [])

/-- Round `r`. -/
def round (r : Nat) : List Instr := core ++ iota r

/-- The 24 rounds. -/
def rounds : List Instr := (List.range 24).flatMap round

/-- The nonvolatile registers, and where they are saved. -/
def saved : List (Reg × Nat) :=
  [(.r2, 32), (.r14, 40), (.r15, 48), (.r16, 56), (.r17, 64), (.r18, 72), (.r19, 80), (.r20, 88),
    (.r21, 96), (.r22, 104), (.r23, 112), (.r24, 120), (.r25, 128), (.r26, 136), (.r27, 144),
    (.r28, 152), (.r29, 160), (.r30, 168), (.r31, 176)]

/-- Save the registers and the state pointer, and store bit 63 alone. -/
def setup : List Instr :=
  saved.map (fun (r, d) => .store .d r .r4 d) ++
    [sts .r3 ptrOff, .lis T0 0x8000, .lsl T0 T0 32, sts T0 hiOff]

/-- Load the lanes. -/
def loadLanes : List Instr := (List.range 25).map fun i => .load .d (lane i) .r3 (8 * i)

/-- The registers the callers keep their variables in (`r26`–`r31`), and
the others. -/
def savedHi : List (Reg × Nat) := saved.drop 13
def savedLo : List (Reg × Nat) := saved.take 13

/-- Where lanes 22–24 are parked while `r26`–`r31` are restored. -/
def parkOff : Nat := 184

/-- Lanes 22–24 parked in the scratch space, and lanes 19–21 moved to the
temporaries, freeing `r26`–`r31`. -/
def park : List Instr :=
  [sts (lane 22) parkOff, sts (lane 23) (parkOff + 8), sts (lane 24) (parkOff + 16),
    .addi T0 (lane 19) 0, .addi T1 (lane 20) 0, .addi T2 (lane 21) 0]

/-- Store the lanes: 0–18 from their registers, 19–21 from the temporaries,
and 22–24 through `r7`–`r9` from where they are parked. -/
def stores : List Instr :=
  (List.range 19).map (fun i => .store .d (lane i) .r3 (8 * i)) ++
    [.store .d T0 .r3 152, .store .d T1 .r3 160, .store .d T2 .r3 168,
      lds .r7 parkOff, .store .d .r7 .r3 176, lds .r8 (parkOff + 8), .store .d .r8 .r3 184,
      lds .r9 (parkOff + 16), .store .d .r9 .r3 192]

/-- Restore `r26`–`r31`, reload the state pointer, and store the lanes. The
stores through a pointer loaded from memory come after the restores of the
registers the callers keep their variables in, so that a taint analysis of
a caller, which cannot tell where they write, still finds those public. -/
def storeLanes : List Instr :=
  park ++ savedHi.map (fun (r, d) => .load .d r .r4 d) ++ lds .r3 ptrOff :: stores

/-- Restore the other registers. -/
def restore : List Instr := savedLo.map fun (r, d) => .load .d r .r4 d

def permute : Prog isa := .block (setup ++ loadLanes ++ rounds ++ storeLanes ++ restore)

end VG.Impl.Sha3.PPC64LE
