module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384Comb
public import VerifiedGarbage.Impl.Fe48.X86_64.P384HComb
public import VerifiedGarbage.Proof.Weierstrass.HambTwo
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop
import VerifiedGarbage.Proof.Weierstrass.X86_64.HEntry
import VerifiedGarbage.Proof.Weierstrass.X86_64.Bits
import VerifiedGarbage.Proof.Weierstrass.X86_64.AddConst
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Mont.WordsCanonical
import VerifiedGarbage.Proof.Framework.X86_64.ZVecKeep

-- separate module: the signed comb for any working space, proved without the code of ECDSA

/-!
# P-384 on x86-64 with AVX512_IFMA: `[k]G` by Hamburg's signed comb

The comb of `Impl/Fe48/X86_64/P384HComb.lean`: `32` combs of `6` teeth in `2`
rounds, one round in each half of the vectors (`Wide.allH_ok`), from the
table of the bits of `X = B + 2^384 ⌊B / 2⌋`, whose digit `c` is round `0`'s of
comb `c` and digit `32 + c` round `1`'s (`hIdx_hi`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384.HComb

open VG VG.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.Weierstrass.OddComb
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.Comb VG.Impl.Fe48.X86_64.P384 VG.Impl.Fe48.X86_64.P384.HComb
open VG.Impl.Mont.X86_64 (sc)
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Fe48.X86_64.Wide (Rd EntOk Sep RhoL RhoM pX eR En sX SumOk WideOk)
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.Comb VG.Proof.Fe48.X86_64.P384 VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64.P384.Comb (rho geo CR cr_iff)
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Spec.P384 (p)
open VG.Impl.Weierstrass.X86_64 (setConst fprogB)
open VG.Proof.X25519.X86_64 (Keeps)
open VG.Impl.Fe48.X86_64.P384.Comb (EN E2 KD KC RI KS WIDE mul8 toR)

attribute [local irreducible] VG.Spec.P384.p

/-! ## The entries -/

section
variable {base : Addr}

/-- The digit's comb's table. -/
theorem table_ok {s : State} {j : Nat} (hj : j < 64) (hb : s.gpr .rbx = BitVec.ofNat 64 j) :
    WP isa (.block table) s fun t => (t.gpr .rdx = s.syms "VG_P384_HCOMB6" + BitVec.ofNat 64 (3072 * (j % 32)) ∧ t.mem = s.mem) ∧ KeepRegs [.rax, .rcx, .rdx] s t := by
  refine wpk _ ?_ rfl
  unfold table
  xrun [hb]
  have s31 : BitVec.signExtend 64 (31 : BitVec 32) = BitVec.ofNat 64 (2 ^ 5 - 1) := by decide
  have w : (BitVec.setWidth 64 (3072 : BitVec 32)).toNat = 3072 := by decide
  have e : (BitVec.ofNat 64 j &&& BitVec.signExtend 64 (31 : BitVec 32)).toNat * (BitVec.setWidth 64 (3072 : BitVec 32)).toNat = 3072 * (j % 32) := by
    rw [BitVec.toNat_and, s31, w, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 2 ^ 5 - 1 < 2 ^ 64),
      Nat.and_two_pow_sub_one_eq_mod, Nat.mul_comm]
  rw [e]
  rfl
end

section
variable {base T : Addr}

/-- The tables: entry `e` of comb `c` is `xy c e`. -/
structure HTab (base T : Addr) (xy : Nat → Nat → Fin p × Fin p) (s : State) : Prop where
  sym : s.syms "VG_P384_HCOMB6" = T
  rd : InRegions (s.rd ++ s.wr) T 98304
  far : Far base T 98304
  val : ∀ c < 32, ∀ e < 32, xy c e = (Fin.ofNat p (wordsVal s.mem T (3072 * c + 96 * e) 6) * rho, Fin.ofNat p (wordsVal s.mem T (3072 * c + 96 * e + 48) 6) * rho)

theorem HTab.word {xy : Nat → Nat → Fin p × Fin p} {s : State} (h : HTab base T xy s) {m : Mem} {W : List (Nat × Nat)} (hU : Unch base W s.mem m) (hW : ∀ w ∈ W, w.1 + w.2 ≤ 8192)
    {a n : Nat} (ha : a + 8 * n ≤ 98304) : wordsVal m T a n = wordsVal s.mem T a n :=
  words_eq n a a fun _ _ => h.far.word hU hW (by omega)

theorem HTab.next {xy : Nat → Nat → Fin p × Fin p} {s t : State} (h : HTab base T xy s) {rs : List Reg} (k : KeepRegs rs s t) {W : List (Nat × Nat)} (hU : Unch base W s.mem t.mem)
    (hW : ∀ w ∈ W, w.1 + w.2 ≤ 8192) (hs : t.syms = s.syms) : HTab base T xy t :=
  ⟨by rw [hs]; exact h.sym, by rw [k.rd, k.wr]; exact h.rd, h.far, fun j hj e he => by
    rw [h.word hU hW (by omega), h.word hU hW (by omega)]; exact h.val j hj e he⟩

/-- Digit `j`'s point: comb `j mod 32`'s entry, negated where its top tooth is clear. -/
def hpt (xy : Nat → Nat → Fin p × Fin p) (X j : Nat) : Fin p × Fin p :=
  ((xy (j % 32) (hIdx X 6 2 j 0)).1, sgn (!hTop X 6 2 j 0) (xy (j % 32) (hIdx X 6 2 j 0)).2)

/-- What making an entry needs: the tables, and the bits of `X` at `TB`. -/
structure HEnt (base T : Addr) (xy : Nat → Nat → Fin p × Fin p) (X : Nat) (s : State) : Prop where
  tab : HTab base T xy s
  bits : ∀ q < 768, s.mem (off base (6272 + q)) = if X.testBit q then 1 else 0

theorem bm_sg (b : Bool) : bmask b = sg b := by cases b <;> rfl

theorem mov9_ok (s : State) : WP isa (.block [.mov .r9 (.reg .rcx)]) s fun t => (t.gpr .r9 = s.gpr .rcx ∧ t.mem = s.mem) ∧ KeepRegs [.r9] s t := by
  refine wpk _ ?_ rfl
  xrun []

end

/-! ## The set-up -/

/-- `B mod 2^384` and `⌊B / 2⌋ mod 2^384` above it: digit `c` of round `0` of
`B` is digit `c` of `X`, digit `c` of round `1` digit `32 + c` (`hIdx_hi`). -/
def hX (B : Nat) : Nat := 2 ^ 384 * (B / 2 % 2 ^ 384) + B % 2 ^ 384

theorem hX_bitG (B w : Nat) {q : Nat} (hq : q < 2 * w) :
    (2 ^ w * (B / 2 % 2 ^ w) + B % 2 ^ w).testBit q = if q < w then B.testBit q else B.testBit (q - w + 1) := by
  rw [Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
  split
  · rw [Nat.testBit_mod_two_pow, decide_eq_true (by assumption : q < w), Bool.true_and]
  · rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega : q - w < w), Bool.true_and, Nat.testBit_div_two_pow (n := 1)]

theorem hX_bit (B : Nat) {q : Nat} (hq : q < 768) : (hX B).testBit q = if q < 384 then B.testBit q else B.testBit (q - 384 + 1) := by
  unfold hX; exact hX_bitG B 384 hq

section
variable {base : Addr}

/-- Byte `b` of a word. -/
theorem byte_word (m : Mem) (base : Addr) (d : Nat) {b : Nat} (hb : b < 8) : m (off base (d + b)) = (word m base d).extractLsb' (8 * b) 8 := by
  show m (base + BitVec.ofNat 64 (d + b)) = (m.readW (base + BitVec.ofNat 64 d) 64).extractLsb' (8 * b) 8
  rw [← Offset.add_add, ← Mem.extractLsb'_read m _ (n := 8) hb]
  rfl

/-- Byte `i` of words that a copy made. -/
theorem copy_byte {m m' : Mem} {o a n : Nat} (h : wordsVal m' base o n = wordsVal m base a n) {i : Nat} (hi : i < 8 * n) :
    m' (off base (o + i)) = m (off base (a + i)) := by
  have hw : word m' base (o + 8 * (i / 8)) = word m base (a + 8 * (i / 8)) :=
    BitVec.eq_of_toNat_eq (by rw [← wordsVal_word (j := i / 8) (n := n) (by omega), ← wordsVal_word (j := i / 8) (n := n) (by omega), h])
  have e (x : Nat) : x + i = x + 8 * (i / 8) + i % 8 := by omega
  rw [e o, e a, byte_word m' base _ (Nat.mod_lt i (by decide)), byte_word m base _ (Nat.mod_lt i (by decide)), hw]

theorem ub {m m' : Mem} {W : List (Nat × Nat)} (h : Unch base W m m') {x : Nat} (hx : x < 8192) (hW : ∀ w ∈ W, x < w.1 ∨ w.1 + w.2 ≤ x) :
    m' (off base x) = m (off base x) :=
  h _ (by rw [Wide.ofs_off' base (by omega)]; exact hW)

/-- `σ`. -/
def sigma : Fin p := Fin.ofNat p sgV

theorem rho_sigma : rho * sigma = 1 := by decide +kernel

theorem c0_lt : c0 < 2 ^ (64 * 6) := by decide +kernel

theorem c0_lt7 : c0 < 2 ^ (64 * (6 + 1)) := by decide +kernel

theorem pow_c : 2 * 2 ^ (64 * 6) ≤ 2 ^ (64 * (6 + 1)) := by decide +kernel

theorem add_lt_of {w c P Q : Nat} (hw : w < P) (hc : c < P) (hPQ : 2 * P ≤ Q) : w + c < Q := by omega

theorem k_c0 {w : Nat} (hw : w < 2 ^ (64 * 6)) : w + c0 < 2 ^ (64 * (6 + 1)) := add_lt_of hw c0_lt pow_c

theorem sg_lt : limbWords sgV < 2 ^ (64 * 8) := by decide +kernel

end

/-! ## The comb -/

/-- What the comb writes. -/
def fW : List (Nat × Nat) := [(736, 192), (2240, 1056), (3296, 304), (3648, 96), (3776, 192), (3968, 64), (4048, 48), (4096, 64), (4160, 2112), (6272, 832)]

end VG.Proof.Fe48.X86_64.P384.HComb
