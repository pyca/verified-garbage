module

public import VerifiedGarbage.Impl.Weierstrass.X86.TComb
public import VerifiedGarbage.Impl.Weierstrass.CombForm

/-!
# Hamburg's signed comb on x86 (32-bit)

`R = [B']P` for the comb of `w` teeth `s` bits apart, in `s` rounds of `nc`
combs (`Proof/Weierstrass/Hamburg.lean`): the bits of `B` are the table of
bytes at `bits` (byte `t` is bit `t`), and comb `c` of round `i` reads the
`w` bits `w s c + i + j s` (`j < w`). Its low `w - 1` teeth `l` and its top
tooth give the entry `l + 1` if the top tooth is set, else `H - l` (`l`
complemented in `w - 1` bits), negated if it is clear (`hdigit`,
`hsignMask`): the table of comb `c` (`nc` tables of `H = 2^(w-1)` affine
points, as `TComb.lean` lays them out) has the entry selected in constant
time, by `TCombCfg.select`, into `E`, and `y = -y` under the mask of the
top tooth. The configuration's `J` is the `s nc` combs of all rounds, so
that its table of bits (`kbytes = w J`) is the comb's `w s nc` bits; its
tables are `nc`.

The rounds run from `s - 1` down to `0`, each over its combs from `nc - 1`
down to `0`, `R = 2 R` between two rounds: the first entry is copied to `A`,
every other one added (`D = A + E`, `A = D`, by the complete addition of
the curve's `CombForm`, for an affine `E`). A doubling adds `A` to itself
(`E = A`, by the form's addition of two projective points).

The counter `esi` is `c + 2²² i` for comb `c` of round `i` (`hctr`), so the
code that selects an entry is emitted once: the table's row is
`esi · 16 n H` modulo `2³²`, comb `c`'s (`2³²` divides `2²² · 16 n H`), the
digit's bits are at `w s (esi mod 256) + (esi >> 22)`, the first entry is
the one at `esi = hctr (nc - 1) (s - 1)`, and a round ends at `esi mod 256 = 0`.
-/

@[expose] public section

namespace VG.Impl.Weierstrass.X86

open VG.X86 VG.Impl.Mont VG.Impl.Mont.X86 VG.Impl.Weierstrass

/-- One bit of the sum of the table of bits at `dst`, the one at `src` (if
any) and the carry `ecx`, into `dst`, the carry out in `ecx`: with `esi -= 1`,
byte `t = m - 1 - esi` (at `ebx + dst`, `ebx = edi + t`), through `eax`, `ebx`
and `edx`. -/
def haddBody (src : Option Nat) (dst m : Nat) : List Instr :=
  [decCounter, .mov .ebx (.imm (BitVec.ofNat 32 (m - 1))), .alu .sub .ebx (.reg .esi),
    .alu .add .ebx (.reg .edi), .movzx8 .eax (at_ .ebx dst)] ++
  (match src with
    | some a => [.movzx8 .edx (at_ .ebx a), .alu .add .eax (.reg .edx)]
    | none => []) ++
  [.alu .add .eax (.reg .ecx), .mov .ecx (.reg .eax), .shift .shr .ecx 1, .alu .and .eax (.imm 1),
    .store8 (at_ .ebx dst) .al, testCounter]

/-- The `m` bytes of the table of bits at `dst` `+=` the table at `src` (if
any) and the carry `ecx`, from byte `0` up. -/
def hadd (src : Option Nat) (dst m : Nat) : Prog isa :=
  .seq (.block [.mov .esi (.imm (BitVec.ofNat 32 m))]) (.loop (.block (haddBody src dst m)) .ne)

/-- One byte of the table of bits at `dst`: its own if `ecx` (`0` or `1`) is
`1`, else the table at `src`'s, `y ^ ((x ^ y) & ecx)`: with `esi -= 1`, byte
`t = m - 1 - esi` (at `ebx + dst`, `ebx = edi + t`), through `eax`, `ebx` and
`edx`. -/
def hselBody (src dst m : Nat) : List Instr :=
  [decCounter, .mov .ebx (.imm (BitVec.ofNat 32 (m - 1))), .alu .sub .ebx (.reg .esi),
    .alu .add .ebx (.reg .edi), .movzx8 .eax (at_ .ebx dst), .movzx8 .edx (at_ .ebx src),
    .alu .xor .eax (.reg .edx), .alu .and .eax (.reg .ecx), .alu .xor .eax (.reg .edx),
    .store8 (at_ .ebx dst) .al, testCounter]

/-- The `m` bytes of the table of bits at `dst` kept if `ecx` is `1`, else
those at `src`. -/
def hsel (src dst m : Nat) : Prog isa :=
  .seq (.block [.mov .esi (.imm (BitVec.ofNat 32 m))]) (.loop (.block (hselBody src dst m)) .ne)

namespace TCombCfg

variable (K : TCombCfg)

/-- The counter of comb `c` of round `i`: `c + 2²² i`. -/
def hctr (c i : Nat) : Nat := c + 4194304 * i

/-- `ecx = edi + w s c + i` for `esi = c + 2²² i`, through `eax` and `edx`. -/
def hwin (s : Nat) : List Instr :=
  [.mov .eax (.reg .esi), .alu .and .eax (.imm 255), .mov .ecx (.imm (BitVec.ofNat 32 (K.w * s))), .mul .ecx,
    .mov .ecx (.reg .eax), .mov .eax (.reg .esi), .shift .shr .eax 22, .alu .add .ecx (.reg .eax),
    .alu .add .ecx (.reg .edi)]

/-- `eax = Σ_{j<k} 2^j [ecx + d + j s]`, by Horner's rule from the top,
through `edx`. -/
def hhorner (s : Nat) : Nat → Nat → List Instr
  | _, 0 => [.mov .eax (.imm 0)]
  | d, k + 1 => hhorner s (d + s) k ++ [.alu .add .eax (.reg .eax), .movzx8 .edx (winByte d),
      .alu .add .eax (.reg .edx)]

/-- The entry, from 1, of comb `esi` into `ebx`: the low `w - 1` teeth `l`,
then `l + 1` if the top tooth is set, else `H - l` (`l` complemented in
`w - 1` bits, by the mask of the top tooth's complement in `edx`), through
`eax`, `ecx` and `edx`. -/
def hdigit (s : Nat) : List Instr :=
  K.hwin s ++ hhorner s K.bits (K.w - 1) ++
  [.movzx8 .edx (winByte (K.bits + (K.w - 1) * s)), .alu .sub .edx (.imm 1), .shift .shr .edx (33 - K.w),
    .alu .xor .eax (.reg .edx), .alu .add .eax (.imm 1), .mov .ebx (.reg .eax)]

/-- `ecx` all ones if the top tooth of comb `esi` is clear (the entry is
negated), through `eax` and `edx`. -/
def hsignMask (s : Nat) : List Instr :=
  K.hwin s ++ [.movzx8 .eax (winByte (K.bits + (K.w - 1) * s)), .alu .sub .eax (.imm 1),
    .mov .ecx (.reg .eax)]

/-- Comb `esi`'s signed entry into `E`: its table's entry selected, and
`y = -y` (through `[neg]`, with zero at `zero`) for a clear top tooth. -/
def hentry (s : Nat) : Prog isa :=
  .seq (.block (K.hdigit s)) <| .seq (.block K.selectR) <|
  .seq (Mont.subCall K.F K.neg K.zero K.E.y) <|
  .seq (.block (K.hsignMask s)) (.block (sel (2 * K.M.n) K.E.y K.E.y K.neg))

/-- `D = A + E` by the form `f`'s complete addition (for an affine `E` if
`aff`), then `A = D`. -/
def addH (f : CombForm) (aff : Bool) : Prog isa :=
  .seq (fprog K.F (f.ops aff K.S K.A K.E K.D)) (.block (copyPt K.M.n K.A K.D))

/-- `ZF` for the first entry: `esi = hctr (nc - 1) (s - 1)`. -/
def hfirst (s nc : Nat) : List Instr :=
  [.alu .cmp .esi (.imm (BitVec.ofNat 32 (hctr (nc - 1) (s - 1))))]

/-- `ZF` for the round's last comb: `esi mod 256 = 0`, through `eax`. -/
def hlast : List Instr := [.mov .eax (.reg .esi), .alu .and .eax (.imm 255)]

/-- Comb `esi - 1`: `esi -= 1`, its signed entry copied to `A` if it is the
first, else added to `A`, and `ZF` for the round's last comb. -/
def stepH (s nc : Nat) (f : CombForm) : Prog isa :=
  .seq (.block [decCounter]) <| .seq (K.hentry s) <| .seq (.block (hfirst s nc)) <|
  .seq (.ite .e (.block (copyPt K.M.n K.A K.E)) (K.addH f true)) (.block hlast)

/-- `A = 2 A`: `E = A`, then `A = A + E`. -/
def dblH (f : CombForm) : Prog isa := .seq (.block (copyPt K.M.n K.E K.A)) (K.addH f false)

/-- A round: its combs from the last down (`esi = hctr nc i` down to
`hctr 0 i`), then, but after round `0`, `A = 2 A` and `esi = hctr nc (i - 1)`,
with `ZF` clear. -/
def roundH (s nc : Nat) (f : CombForm) : Prog isa :=
  .seq (.loop (K.stepH s nc f) .ne) <| .seq (.block [testCounter]) <|
  .ite .e (.block []) <| .seq (K.dblH f) <|
  .block [.alu .sub .esi (.imm (BitVec.ofNat 32 4194304)), .alu .add .esi (.imm (BitVec.ofNat 32 nc)),
    testCounter]

/-- Hamburg's signed comb of `s` rounds of `nc` combs: `esi = hctr nc (s - 1)`,
then the rounds from `s - 1` down. -/
def combH (s nc : Nat) (f : CombForm) : Prog isa :=
  .seq (.block [.mov .esi (.imm (BitVec.ofNat 32 (hctr nc (s - 1))))]) (.loop (K.roundH s nc f) .ne)

end TCombCfg

end VG.Impl.Weierstrass.X86
