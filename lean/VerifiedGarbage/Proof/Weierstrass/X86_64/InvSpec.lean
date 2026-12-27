module

public import VerifiedGarbage.Impl.Weierstrass.X86_64.Inv
public import VerifiedGarbage.Impl.Weierstrass.X86_64.Inv52
public import VerifiedGarbage.Impl.Weierstrass.X86_64.Inv30
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Pow
public import VerifiedGarbage.Proof.Weierstrass.Law
public import VerifiedGarbage.Proof.Framework.IsPrime

/-!
# Inversion by divsteps on x86-64: what it computes

What the proofs of the functions that invert need, without the algebra of
its proof (`InvMain.lean`): the slots (`InvLay`), what the inversion writes
(`invW`), the configuration's facts about the modulus (`InvOk`: batches
enough for its bits, and the constants), and `InvSound m`, that the
inversion leaves `[acc] = [base]^(m - 2)` (in Montgomery form), which a prime
`m` gives (`InvSounds`). The proof of that needs Mathlib's algebra, so the
proofs of the functions take it as a hypothesis, and a curve's law on
x86-64 (`HasLawInv`, `Proof/<Curve>/X86_64/Law.lean`) supplies it with its
group law.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass

/-- The words of the inversion's working area: `8 n + 8`. -/
def invTbl (n : Nat) : Nat := 8 * (8 * n + 8)

/-- The inversion's slots: the result, the input and the working area in the
working space, apart, and the modulus and its temporary area apart from them. -/
structure InvLay (P : InvCfg) (size : Nat) : Prop where
  n4 : 4 ≤ P.M.n
  n10 : P.M.n < 10
  acc : P.acc + 8 * P.M.n ≤ size
  base : P.base + 8 * P.M.n ≤ size
  tbl : P.tbl + invTbl P.M.n ≤ size
  mo : P.M.mo + 8 * P.M.n ≤ size
  tmp : P.M.tmp + 8 * P.M.n ≤ size
  acc_base : P.acc + 8 * P.M.n ≤ P.base ∨ P.base + 8 * P.M.n ≤ P.acc
  acc_tbl : P.acc + 8 * P.M.n ≤ P.tbl ∨ P.tbl + invTbl P.M.n ≤ P.acc
  base_tbl : P.base + 8 * P.M.n ≤ P.tbl ∨ P.tbl + invTbl P.M.n ≤ P.base
  acc_tmp : P.acc + 8 * P.M.n ≤ P.M.tmp ∨ P.M.tmp + 8 * P.M.n ≤ P.acc
  tbl_tmp : P.tbl + invTbl P.M.n ≤ P.M.tmp ∨ P.M.tmp + 8 * P.M.n ≤ P.tbl
  mo_acc : P.M.mo + 8 * P.M.n ≤ P.acc ∨ P.acc + 8 * P.M.n ≤ P.M.mo
  mo_tbl : P.M.mo + 8 * P.M.n ≤ P.tbl ∨ P.tbl + invTbl P.M.n ≤ P.M.mo
  mo_tmp : P.M.mo + 8 * P.M.n ≤ P.M.tmp ∨ P.M.tmp + 8 * P.M.n ≤ P.M.mo

/-- The registers the inversion changes: a power's and the count of batches in `r14`. -/
def invClob (n : Nat) : List Reg := .r14 :: powClob n

theorem mem_invClob_of_powClob {n : Nat} {r : Reg} (h : r ∈ powClob n) : r ∈ invClob n :=
  List.mem_cons_of_mem _ h

/-- What the inversion writes: the result, the working area and the modulus's temporary area. -/
def invW (P : InvCfg) : List (Nat × Nat) :=
  [(P.acc, 8 * P.M.n), (P.tbl, invTbl P.M.n), (P.M.tmp, 8 * P.M.n)]

/-- The inversion is the modulus's: batches enough for its divsteps to end
(`Divstep.divsteps_modulus`), counts the loop can take, and
the constants `C = 2^(5 B) R³ mod m` and `Cn = m - C`. -/
structure InvOk (P : InvCfg) (m : Nat) : Prop where
  B1 : 1 ≤ P.B
  B16 : P.B < 2 ^ 16
  C : P.C = 2 ^ (5 * P.B) * (2 ^ (64 * P.M.n)) ^ 3 % m
  Cpos : 0 < P.C
  Cn : P.Cn = m - P.C
  bound : (P.M.n ≤ 4 ∧ 590 ≤ 59 * P.B) ∨ (P.M.n ≤ 5 ∧ 738 ≤ 59 * P.B) ∨ (P.M.n ≤ 6 ∧ 885 ≤ 59 * P.B) ∨
    (P.M.n ≤ 8 ∧ 1180 ≤ 59 * P.B) ∨ (m.log2 < 521 ∧ 1201 ≤ 59 * P.B)

/-- A shared inversion's constants, which its caller stores (`InvCfg.seed`):
the seed `2^(5 B) R² mod m` at `sd` and `-m⁻¹ mod 2^64` at `md`, in the
working space and the seed apart from the working area. -/
def SeedOk (P : InvCfg) (size m : Nat) (mem : Mem) (base : Addr) : Prop :=
  match P.seed with
  | none => True
  | some (sd, md) => sd + 8 * P.M.n ≤ size ∧ md + 8 ≤ size ∧
      (sd + 8 * P.M.n ≤ P.tbl ∨ P.tbl + invTbl P.M.n ≤ sd) ∧
      wordsVal mem base sd P.M.n = P.seedOf m ∧ word mem base md = P.M.minv

/-- The inversion modulo `m` leaves `[acc] = [base]^(m - 2)` (in Montgomery form). -/
def InvSound (m : Nat) [NeZero m] : Prop :=
  ∀ {P : InvCfg} {base : Addr} {size : Nat}, InvLay P size → 2 < m → UnitMod m (2 ^ (64 * P.M.n)) →
    ∀ {s : State}, Scr s base size → ModOkW P.M size m s.mem base → wordsVal s.mem base P.base P.M.n < m →
      InvOk P m → SeedOk P size m s.mem base → WP isa (InvCfg.inv P) s fun s' =>
        KeepRegs (invClob P.M.n) s s' ∧ Unch base (invW P) s.mem s'.mem ∧
        wordsVal s'.mem base P.acc P.M.n < m ∧
        toM m (2 ^ (64 * P.M.n)) (wordsVal s'.mem base P.acc P.M.n) =
          toM m (2 ^ (64 * P.M.n)) (wordsVal s.mem base P.base P.M.n) ^ (m - 2)

/-- Every prime modulus's inversion is sound (`InvMain.lean`'s `invSound_of_toM`
and `InvArith.lean`'s `invToM_of_prime`). -/
def InvSounds : Prop := ∀ {m : Nat} [NeZero m], IsPrime m → InvSound m

/-- The IFMA inversion's slots (`Inv52.Cfg`): the modulus, the input, the seed
`2^19 R² mod m`, `-m⁻¹ mod 2^64` and the result in the working space, apart from
its working area (`Inv52.FRAME` bytes at `fb`); its shape (six words in eight limbs);
and its passes enough for its divsteps. -/
structure Lay52 (C : Inv52.Cfg) (size : Nat) : Prop where
  fb : C.fb + Inv52.FRAME ≤ size
  fb31 : C.fb < 2 ^ 31
  mo : C.mo + 8 * C.n ≤ size
  x : C.x + 8 * C.n ≤ size
  st : C.st + 8 * C.n ≤ size
  minv : C.minv + 8 ≤ size
  out : C.out + 8 * C.n ≤ size
  amo : C.mo + 8 * C.n ≤ C.fb ∨ C.fb + Inv52.FRAME ≤ C.mo
  ax : C.x + 8 * C.n ≤ C.fb ∨ C.fb + Inv52.FRAME ≤ C.x
  ast : C.st + 8 * C.n ≤ C.fb ∨ C.fb + Inv52.FRAME ≤ C.st
  ami : C.minv + 8 ≤ C.fb ∨ C.fb + Inv52.FRAME ≤ C.minv
  aout : C.out + 8 * C.n ≤ C.fb ∨ C.fb + Inv52.FRAME ≤ C.out
  amout : C.out + 8 * C.n ≤ C.mo ∨ C.mo + 8 * C.n ≤ C.out
  shape : (C.n = 6 ∧ C.L = 8 ∧ C.gap = 3 ∧ 18 ≤ C.passes) ∨ (C.n = 9 ∧ C.L = 11 ∧ C.gap = 2 ∧ 24 ≤ C.passes)
  p2 : C.passes ≤ 28

/-- The IFMA inversion (`Inv52.code`) leaves `[out] = [x]^(m - 2)` (in Montgomery form,
`R = 2^(64 n)`), writing only its working area and `out`: `invSoundsI` for a prime `m`
(`Inv52/Code.lean`). -/
def InvSoundI (m : Nat) [NeZero m] : Prop :=
  ∀ {C : Inv52.Cfg} {base : Addr} {size : Nat}, Lay52 C size → 2 < m → UnitMod m (2 ^ (64 * C.n)) →
    (C.n = 9 → m < 2 ^ 521) → ∀ {s : State}, Scr s base size → wordsVal s.mem base C.mo C.n = m → wordsVal s.mem base C.x C.n < m →
      wordsVal s.mem base C.st C.n = Inv52.seed C m →
      ((word s.mem base C.minv).toNat * (word s.mem base C.mo).toNat) % 2 ^ 64 = 2 ^ 64 - 1 →
      WP isa (Inv52.code C) s fun s' =>
        KeepRegs (invClob C.n) s s' ∧ Unch base [(C.fb, Inv52.FRAME), (C.out, 8 * C.n)] s.mem s'.mem ∧
        wordsVal s'.mem base C.out C.n < m ∧
        toM m (2 ^ (64 * C.n)) (wordsVal s'.mem base C.out C.n) =
          toM m (2 ^ (64 * C.n)) (wordsVal s.mem base C.x C.n) ^ (m - 2)

/-- The IFMA inversion is sound for every prime modulus (`invSoundsI`, `Inv52/Code.lean`). -/
def InvSoundsI : Prop := ∀ {m : Nat} [NeZero m], IsPrime m → InvSoundI m

/-- The AVX2 inversion's slots: those of the IFMA inversion (`Lay52`), apart from its
larger working area (`Inv30.FRAME` bytes at `fb`). -/
structure Lay30 (C : Inv52.Cfg) (size : Nat) : Prop where
  fb : C.fb + Inv30.FRAME ≤ size
  fb31 : C.fb < 2 ^ 31
  mo : C.mo + 48 ≤ size
  x : C.x + 48 ≤ size
  st : C.st + 48 ≤ size
  minv : C.minv + 8 ≤ size
  out : C.out + 48 ≤ size
  amo : C.mo + 48 ≤ C.fb ∨ C.fb + Inv30.FRAME ≤ C.mo
  ax : C.x + 48 ≤ C.fb ∨ C.fb + Inv30.FRAME ≤ C.x
  ast : C.st + 48 ≤ C.fb ∨ C.fb + Inv30.FRAME ≤ C.st
  ami : C.minv + 8 ≤ C.fb ∨ C.fb + Inv30.FRAME ≤ C.minv
  aout : C.out + 48 ≤ C.fb ∨ C.fb + Inv30.FRAME ≤ C.out
  p1 : 18 ≤ C.passes
  p2 : C.passes ≤ 28

/-- The AVX2 inversion (`Inv30.code`) leaves `[out] = [x]^(m - 2)` (in Montgomery form,
`R = 2^384`), for `m` above `2^364`, writing only its working area and `out`:
`invSoundsA` for a prime `m` (`Inv30/Main.lean`). -/
def InvSoundA (m : Nat) [NeZero m] : Prop :=
  ∀ {C : Inv52.Cfg} {base : Addr} {size : Nat}, Lay30 C size → 2 ^ 364 < m → UnitMod m (2 ^ 384) →
    ∀ {s : State}, Scr s base size → wordsVal s.mem base C.mo 6 = m → wordsVal s.mem base C.x 6 < m →
      wordsVal s.mem base C.st 6 = Inv30.seed m →
      ((word s.mem base C.minv).toNat * (word s.mem base C.mo).toNat) % 2 ^ 64 = 2 ^ 64 - 1 →
      WP isa (Inv30.code C) s fun s' =>
        KeepRegs (invClob 6) s s' ∧ Unch base [(C.fb, Inv30.FRAME), (C.out, 48)] s.mem s'.mem ∧
        wordsVal s'.mem base C.out 6 < m ∧
        toM m (2 ^ 384) (wordsVal s'.mem base C.out 6) = toM m (2 ^ 384) (wordsVal s.mem base C.x 6) ^ (m - 2)

/-- The AVX2 inversion is sound for every prime modulus (`invSoundsA`, `Inv30/Main.lean`). -/
def InvSoundsA : Prop := ∀ {m : Nat} [NeZero m], IsPrime m → InvSoundA m

/-- The group law of `C` and the soundness of the inversions, as a value: what a
curve's proofs on x86-64 take (`Proof/<Curve>/X86_64/Law.lean`), as `HasLaw` is
on the other targets. -/
structure HasLawInv (C : Spec.Weierstrass.Curve) : Type where
  law : Law C
  inv : InvSounds

theorem ofMod_C (M : Mod) (acc base tbl m : Nat) :
    (InvCfg.ofMod M acc base tbl m).C =
      2 ^ (5 * (InvCfg.ofMod M acc base tbl m).B) * (2 ^ (64 * M.n)) ^ 3 % m := rfl

theorem ofMod_Cn (M : Mod) (acc base tbl m : Nat) :
    (InvCfg.ofMod M acc base tbl m).Cn = m - (InvCfg.ofMod M acc base tbl m).C := rfl

/-- `InvOk` for `InvCfg.ofMod`: its constant nonzero, and its batches for the modulus's words. -/
theorem InvOk.ofMod {M : Mod} {acc base tbl m : Nat} (hC : 0 < (InvCfg.ofMod M acc base tbl m).C)
    (hm : M.n ≤ 8 ∨ m.log2 < 521) : InvOk (InvCfg.ofMod M acc base tbl m) m := by
  obtain hB : (M.n ≤ 4 ∧ (InvCfg.ofMod M acc base tbl m).B = 10) ∨ (M.n ≤ 5 ∧ (InvCfg.ofMod M acc base tbl m).B = 13) ∨
      (M.n ≤ 6 ∧ (InvCfg.ofMod M acc base tbl m).B = 15) ∨ (M.n ≤ 8 ∧ (InvCfg.ofMod M acc base tbl m).B = 20) ∨
      (8 < M.n ∧ (InvCfg.ofMod M acc base tbl m).B = 21) := by
    simp only [InvCfg.ofMod]; (repeat' split) <;> omega_arith
  refine ⟨?_, ?_, ofMod_C _ _ _ _ _, hC, ofMod_Cn _ _ _ _ _, ?_⟩
  · omega_using [hB]
  · omega_using [hB]
  · show (M.n ≤ 4 ∧ _) ∨ (M.n ≤ 5 ∧ _) ∨ (M.n ≤ 6 ∧ _) ∨ (M.n ≤ 8 ∧ _) ∨ (_ ∧ _)
    rcases hB with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e]
    · exact .inl ⟨h, by decide⟩
    · exact .inr (.inl ⟨h, by decide⟩)
    · exact .inr (.inr (.inl ⟨h, by decide⟩))
    · exact .inr (.inr (.inr (.inl ⟨h, by decide⟩)))
    · exact .inr (.inr (.inr (.inr ⟨hm.resolve_left (Nat.not_le.2 h), by decide⟩)))

/-- The layout does not depend on the seed. -/
theorem InvLay.withSeed {P : InvCfg} {size : Nat} (h : InvLay P size) (x : Option (Nat × Nat)) :
    InvLay { P with seed := x } size :=
  ⟨h.n4, h.n10, h.acc, h.base, h.tbl, h.mo, h.tmp, h.acc_base, h.acc_tbl, h.base_tbl, h.acc_tmp, h.tbl_tmp,
    h.mo_acc, h.mo_tbl, h.mo_tmp⟩

/-- Nor do the batches and constants. -/
theorem InvOk.withSeed {P : InvCfg} {m : Nat} (h : InvOk P m) (x : Option (Nat × Nat)) :
    InvOk { P with seed := x } m :=
  ⟨h.B1, h.B16, h.C, h.Cpos, h.Cn, h.bound⟩

end VG.Proof.Weierstrass.X86_64
