module

public import VerifiedGarbage.Impl.Ecdsa.PPC64LE.HComb
public import VerifiedGarbage.Impl.Weierstrass.PPC64LE.TCombHI

/-!
# `[k]G` by Hamburg's signed comb, from a slot, on PPC64LE, for wide curves

`Cfg.hGen` (`Impl/Ecdsa/PPC64LE/HComb.lean`) for a curve whose coordinates
do not fit the point functions (more than 6 words): `B = k + c₀` (`n + 1`
words, `c₀ = (2^N - 1 - n) / 2`) into `ACC` (and `PT`'s first word), by a
chain of additions with `c₀` (at `DX`), as `hPrep` does, but its bits into
the fifth table of bits (`hbW`, `64 (n + 1)` bytes past the four tables the
stages use), since the comb with the addition inlined (`combHI`,
`Impl/Weierstrass/PPC64LE/TCombHI.lean`) works in the ladder's slots, and the
comb's `N` bits are more than the `64 n` of the table of `k`'s bits. The
curves this is for have `N` above their scalars' bits, so `k` needs no
reduction.
-/

@[expose] public section

namespace VG.Impl.Ecdsa.PPC64LE

open VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE VG.Impl.Mont.PPC64LE

namespace Cfg

variable (c : Cfg)

/-- Where the bits of `B` go: the fifth table of bits. -/
def hbW : Nat := bitsAt c.n 4

/-- `B = k + c₀` into `ACC` (`n + 1` words), from `k` at `src`, and its bits
to `hbW`. -/
def hPrepWC (c0 src : Nat) : Prog isa :=
  .seq (.block (setConst (c.n + 1) (c.sl DX) c0 ++
    chain false .r3 (c.sl src) .r3 (c.sl DX) (c.sl ACC) c.n ++
    [.load .d .r11 .r3 (c.sl DX + 8 * c.n), .addze .r11 .r11, .store .d .r11 .r3 (c.sl ACC + 8 * c.n)]))
  (bits (c.sl ACC) c.hbW (8 * (c.n + 1)))

/-- `hPrepWC` for `c₀ = hC0 N`. -/
def hPrepW (N src : Nat) : Prog isa := c.hPrepWC (c.hC0 N) src

/-- `k mod n` into `PT`, from `k < 2n` in `DX` (`n` words): `hRed` after its
copy, which the caller makes, before the call. -/
def hRedT : List Instr :=
  [.li .r11 0, .store .d .r11 .r3 (c.sl DX + 8 * c.n), .addi .r4 .r3 (c.sl PT), setMo c.MN'] ++
    csub c.MN' (c.sl DX)

/-- `B = k mod n + c₀` into `ACC` (`n + 1` words), from `k < 2n` in `DX`
(`hRedT`, into `PT`), and its bits to `hbW`. -/
def hPrepWR (c0 : Nat) : Prog isa := .seq (.block c.hRedT) (c.hPrepWC c0 PT)

/-- `R = [k]G` by the comb `K` of `s` rounds and `N = w s J` bits, with the
addition inlined by the curve's form (for `a = -3`, `b` in `ACC`), from `k`
at `src`. -/
def hGenW (K : TCombCfg) (s src : Nat) : Prog isa :=
  .seq (c.hPrepW (K.w * s * K.J) src) (K.combHI c.hbW s c.hForm (c.sl ACC) (c.mont c.C.b))

/-- The three slots past the numbered ones (`nslots`), where the comb with
one Jacobian accumulator (`combBI`) keeps it. -/
def accW : Pt := ⟨c.sl nslots, c.sl (nslots + 1), c.sl (nslots + 2)⟩

/-- `hGenW` by the comb with one Jacobian accumulator in `accW` (`combBI`),
its combs in ascending order. -/
def hGenWA (K : TCombCfg) (s src : Nat) : Prog isa :=
  .seq (c.hPrepW (K.w * s * K.J) src) (K.combBI c.hbW s c.hForm (c.sl ACC) (c.mont c.C.b) c.accW)

end Cfg

end VG.Impl.Ecdsa.PPC64LE
