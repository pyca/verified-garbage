module

public import VerifiedGarbage.Impl.Ecdsa.PPC64LE.MulG
public import VerifiedGarbage.Impl.Weierstrass.PPC64LE.TCombHZ

/-!
# `vg_<curve>_mul_g` by Hamburg's signed comb with XYZZ additions, on PPC64LE

`[k]G` by `TCombCfg.combZ` (`Impl/Weierstrass/PPC64LE/TCombHZ.lean`), for
`k` at `src` below twice the first of `ms` (`2n` for no `ms`):

* `k mod n` into `PT` (`hRedZ`: `k mod m` for each `m` of `ms`, multiples of
  `n`, each below twice the next, then `mod n`), then `B = k mod n + c₀` and
  its bits into the fifth table of bits (`hPrepW`, from `PT`);
* the comb and the projective output (`outOpsZ`);
* `Y = R mod p` where `Z = 0`, for `O`;
* the results the comb's incomplete additions cannot give: for each
  `(k₁, x, y)` of `fix`, `R = (x R : y R : R) mod p` where the scalar at `src`
  is `k₁` (`hfixZ`).

All of it is `vg_<curve>_mul_g` (`gCallR`, which keeps the comb's `r30` too): from `k` at `PT`, with no fix-ups (`hGenZGP`, whose
caller copies `k` to `PT`, `hGenZGFrom`), or from `k` at a slot the comb keeps, with fix-ups
(`hGenZGS`, `hGenZGSFrom`).
-/

-- separate module: only the generators of the curves on this comb use it.

@[expose] public section

namespace VG.Impl.Ecdsa.PPC64LE

open VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE VG.Impl.Mont.PPC64LE

namespace Cfg

variable (c : Cfg)

/-- `[src] mod [mo]` into `PT`, for `[src] < 2 [mo]`: `[src]` and a zero top
word to `DX`, `r4 = &PT`, `r7 = &[mo]`, then the conditional subtraction. -/
def redAt (mo src : Nat) : List Instr :=
  copy c.n (c.sl DX) (c.sl src) ++ [.li .r11 0, .store .d .r11 .r3 (c.sl DX + 8 * c.n),
    .addi .r4 .r3 (c.sl PT), setMo { c.MN' with mo := c.sl mo }] ++ csub { c.MN' with mo := c.sl mo } (c.sl DX)

/-- `[src] mod n` into `PT`: `mod m` for each `m` of `ms` (set at `TX`) in
turn, the first from `src` and the others from `PT`, then `mod n`. -/
def hRedZ (src : Nat) : List Nat → List Instr
  | [] => c.redAt MN src
  | m :: ms => setConst c.n (c.sl TX) m ++ c.redAt TX src ++ hRedZ PT ms

/-- The mask `r5` of `[src] ≠ v` (`n` words; all ones if it is not):
`2^(64 n) - v` to `DX`, its sum with `[src]` to `ACC` (zero exactly where
`[src] = v`), then `nonzero`. -/
def neMask (src v : Nat) : List Instr :=
  setConst c.n (c.sl DX) (2 ^ (64 * c.n) - v) ++ chain false .r3 (c.sl src) .r3 (c.sl DX) (c.sl ACC) c.n ++
    c.nonzero (c.sl ACC)

/-- `R = (x R : y R : R) mod p` where the scalar at `src` is `f.1`, for
`f = (k₁, x, y)`: the constant point to `T`, then the selection by the mask
of `[src] ≠ k₁`. -/
def hfixZ (src : Nat) (f : Nat × Nat × Nat) : List Instr :=
  c.neMask src f.1 ++ [mov .r10 .r5] ++
  setConst c.n (c.sl TX) (c.mont f.2.1) ++ setConst c.n (c.sl TY) (c.mont f.2.2) ++
  setConst c.n (c.sl TZ) (c.mont 1) ++ selPt c.n (c.pt RX RY RZ) (c.pt TX TY TZ) (c.pt RX RY RZ)

/-- `Y = R mod p` where `Z = 0`, then the fix-ups of `fix`. -/
def hTailZ (src : Nat) (fix : List (Nat × Nat × Nat)) : List Instr :=
  c.nonzero (c.sl RZ) ++ [mov .r10 .r5] ++ sel c.n (c.sl RY) (c.sl ONEP) (c.sl RY) ++ fix.flatMap (c.hfixZ src)

/-- `R = [k]G` by `combZ` of `s` rounds, all in `vg_<curve>_mul_g` (`gCallR`), from `k` in `PT`,
for a curve with no fix-ups: `k mod n` into `PT` (`hRedZ`), `B` and its bits (`hPrepW`), the comb and
its output, then `Y = R mod p` where `Z = 0` (`hTailZ`). -/
def hGenZGP (K : TCombCfg) (s : Nat) (ms : List Nat) : Prog isa :=
  c.gCallR (.seq (.block (c.hRedZ PT ms)) <| .seq (c.hPrepW (K.w * s * K.J) PT) <|
    .seq (K.combZ c.hbW s) <| .seq (fprog K.F K.outOpsZ) (.block (c.hTailZ PT [])))

/-- `hGenZGP` from `k` at `src`: `k` to `PT`, then the call. -/
def hGenZGFrom (K : TCombCfg) (s src : Nat) (ms : List Nat) : Prog isa :=
  .seq (.block (copy c.n (c.sl PT) (c.sl src))) (c.hGenZGP K s ms)

/-- `R = [k]G` by `combZ` of `s` rounds, all in `vg_<curve>_mul_g` (`gCallR`), from `k` at `src`,
which the comb keeps: `k mod n` into `PT` (`hRedZ`), `B` and its bits (`hPrepW`), the comb and
its output, then `hTailZ`, whose fix-ups `fix` compare `k` at `src`. -/
def hGenZGS (K : TCombCfg) (s src : Nat) (ms : List Nat) (fix : List (Nat × Nat × Nat)) : Prog isa :=
  c.gCallR (.seq (.block (c.hRedZ src ms)) <| .seq (c.hPrepW (K.w * s * K.J) PT) <|
    .seq (K.combZ c.hbW s) <| .seq (fprog K.F K.outOpsZ) (.block (c.hTailZ src fix)))

/-- `hGenZGS` from `k` at `src`: `k` to `dst`, then the call. -/
def hGenZGSFrom (K : TCombCfg) (s src dst : Nat) (ms : List Nat) (fix : List (Nat × Nat × Nat)) : Prog isa :=
  .seq (.block (copy c.n (c.sl dst) (c.sl src))) (c.hGenZGS K s dst ms fix)

end Cfg

end VG.Impl.Ecdsa.PPC64LE
