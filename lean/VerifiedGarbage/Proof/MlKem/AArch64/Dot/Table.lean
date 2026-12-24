module

public import VerifiedGarbage.Impl.MlKem.AArch64.Ntt16.Readonly
import VerifiedGarbage.Proof.MlKem.AArch64.Barrett
import VerifiedGarbage.Proof.MlKem.AArch64.NttVec
import VerifiedGarbage.Proof.Framework.AArch64.SimdMem
import VerifiedGarbage.Proof.MlKem.Arith
import VerifiedGarbage.Proof.Sha3.AArch64.Sums
public import VerifiedGarbage.Proof.MlKem.Ntt
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.MlKem.AArch64.Ntt16.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Proof.MlKem.AArch64.Common
public import VerifiedGarbage.Proof.MlKem.AArch64.Vec
public import VerifiedGarbage.Proof.MlKem.AArch64.Coeff16
public import VerifiedGarbage.Proof.MlKem.PolyContract
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.MlKem.AArch64.HashProof
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Omega
public import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.Framework.Mem

/-!
# ML-KEM's dot product on AArch64: its sums, its reduction and the table of `γ`

The dot product accumulates signed products of a coefficient in `[0, q)` and one of the NTT's
output, in 32-bit lanes: `WSum` says what a lane of each of its three sums holds, `WSum.next` adds
a product of polynomials, and `WSum.finish` reduces them to a pair of coefficients of the result.
`GammaArtifact` is the table of `γ`.
-/

@[expose] public section
namespace VG.Proof.MlKem.AArch64.Dot
open VG VG.AArch64 VG.Spec.MlKem VG.Proof.MlKem
open VG.Proof.MlKem.AArch64.Ntt16 (Rep)

/-! ## The sums -/

theorem multiply_even_val (F G : Poly) {i : Nat} (hi : i < 128) :
    ((multiplyNTTs F G)[2*i]!).val =
      ((F[2*i]!).val*(G[2*i]!).val + (F[2*i+1]!).val*(G[2*i+1]!).val*(gamma i).val)%q := by
  rw [multiplyNTTs_even F G hi,val_add',val_mul,val_mul,val_mul,Nat.mod_mul_mod,←Nat.add_mod]

theorem multiply_odd_val (F G : Poly) {i : Nat} (hi : i < 128) :
    ((multiplyNTTs F G)[2*i+1]!).val =
      ((F[2*i]!).val*(G[2*i+1]!).val + (F[2*i+1]!).val*(G[2*i]!).val)%q := by
  rw [multiplyNTTs_odd F G hi,val_add',val_mul,val_mul,←Nat.add_mod]

/-- The lanes `x`, `y` and `z` of the sums of the products of the even coefficients, of the odd ones and
of the cross terms, after `n` products of polynomials, for pair `i` of their sum `P`. -/
structure WSum (x y z : BitVec 32) (n : Nat) (P : Poly) (i : Nat) : Prop where
  even : -(60862464 * (n : Int)) ≤ x.toInt ∧ x.toInt ≤ 60862464 * (n : Int)
  odd : -(60862464 * (n : Int)) ≤ y.toInt ∧ y.toInt ≤ 60862464 * (n : Int)
  cross : -(121724928 * (n : Int)) ≤ z.toInt ∧ z.toInt ≤ 121724928 * (n : Int)
  fst : (x.toInt + y.toInt * ((gamma i).val : Int)) % 3329 = ((P[2 * i]!).val : Int)
  snd : z.toInt % 3329 = ((P[2 * i + 1]!).val : Int)

theorem WSum.zero {i : Nat} (hi : i < 128) : WSum 0 0 0 0 zero i :=
  ⟨by decide, by decide, by decide,
    by rw [zero_get (show 2 * i < 256 by omega_using [hi])]; rw [show (0 : BitVec 32).toInt = 0 from rfl, Int.zero_mul]; rfl,
    by rw [zero_get (show 2 * i + 1 < 256 by omega_using [hi])]; rfl⟩

theorem bmod32_id {x : Int} (h : -2147483648 ≤ x) (h' : x < 2147483648) : x.bmod (2 ^ 32) = x :=
  Int.bmod_eq_of_le (m := 4294967296) (by omega_using [h]) (by omega_using [h'])

/-- A product added to a lane (SMLAL). -/
theorem mac_toInt {x : BitVec 32} {f g : BitVec 16} {a b : Zq} (hf : Rep f a 0 3328) (hg : Rep g b (-18288) 18288)
    (h : -1073741824 ≤ x.toInt ∧ x.toInt ≤ 1073741824) :
    (x + f.signExtend 32 * g.signExtend 32).toInt = x.toInt + f.toInt * g.toInt ∧
      -60862464 ≤ f.toInt * g.toInt ∧ f.toInt * g.toInt ≤ 60862464 := by
  have hp : (f.toInt * g.toInt).natAbs ≤ 3328 * 18288 := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (by have := hf.lo; have := hf.hi; omega) (by have := hg.lo; have := hg.hi; omega)
  rw [BitVec.toInt_add, BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (by decide),
    BitVec.toInt_signExtend_of_le (by decide), Int.add_bmod_bmod]
  refine ⟨bmod32_id ?_ ?_, ?_, ?_⟩ <;> omega_using [hp, h]

theorem rep_mul {f g : BitVec 16} {a b : Zq} {l h l' h' : Int} (hf : Rep f a l h) (hg : Rep g b l' h') :
    f.toInt * g.toInt % 3329 = ((a.val * b.val : Nat) : Int) % 3329 := by
  rw [Int.mul_emod, hf.mod, hg.mod, Int.natCast_mul]

/-- The products of a pair of coefficients of `F` and one of `G`. -/
theorem WSum.next {x y z : BitVec 32} {fe fo ge go : BitVec 16} {n i : Nat} {P F G : Poly} (h : WSum x y z n P i)
    (hn : n < 4) (hi : i < 128) (hfe : Rep fe (F[2 * i]!) 0 3328) (hfo : Rep fo (F[2 * i + 1]!) 0 3328)
    (hge : Rep ge (G[2 * i]!) (-18288) 18288) (hgo : Rep go (G[2 * i + 1]!) (-18288) 18288) :
    WSum (x + fe.signExtend 32 * ge.signExtend 32) (y + fo.signExtend 32 * go.signExtend 32)
      (z + fe.signExtend 32 * go.signExtend 32 + fo.signExtend 32 * ge.signExtend 32) (n + 1)
      (add P (multiplyNTTs F G)) i := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨e1, b1⟩ := mac_toInt (x := x) hfe hge (by omega_using [h1, hn])
  obtain ⟨e2, b2⟩ := mac_toInt (x := y) hfo hgo (by omega_using [h2, hn])
  obtain ⟨e3, b3⟩ := mac_toInt (x := z) hfe hgo (by omega_using [h3, hn])
  obtain ⟨e4, b4⟩ := mac_toInt (x := z + fe.signExtend 32 * go.signExtend 32) hfo hge (by omega_using [e3, b3, h3, hn])
  refine ⟨by omega_using [e1, b1, h1], by omega_using [e2, b2, h2], by omega_using [e3, b3, e4, b4, h3], ?_, ?_⟩
  · rw [add_get _ _ (show 2 * i < 256 by omega_using [hi]), val_add', multiply_even_val _ _ hi, e1, e2, Int.add_mul]
    have m1 := rep_mul hfe hge
    have m2 : fo.toInt * go.toInt * ((gamma i).val : Int) % 3329 =
        (((F[2 * i + 1]!).val * (G[2 * i + 1]!).val * (gamma i).val : Nat) : Int) % 3329 := by
      rw [Int.mul_emod, rep_mul hfo hgo, Int.natCast_mul _ (gamma i).val, ← Int.mul_emod]
    simp only [q_eq]
    omega_using [m1, m2, h4]
  · rw [add_get _ _ (show 2 * i + 1 < 256 by omega_using [hi]), val_add', multiply_odd_val _ _ hi, e4, e3]
    have m1 := rep_mul hfe hgo
    have m2 := rep_mul hfo hge
    simp only [q_eq]
    omega_using [m1, m2, h5]

/-! ## The reduction -/

/-- `x - ⌊x · M / 2³¹⌋ · q` (SQDMULH, MLS). -/
def barr (x : BitVec 32) : BitVec 32 := x - BitVec.ofInt 32 ((2 * x.toInt * 645084) >>> 32) * 3329#32

theorem barr_toInt {x : BitVec 32} (h : -486899712 ≤ x.toInt ∧ x.toInt ≤ 486899712) :
    -225 ≤ (barr x).toInt ∧ (barr x).toInt ≤ 3553 ∧ (barr x).toInt % 3329 = x.toInt % 3329 := by
  have e : (barr x).toInt = x.toInt - x.toInt * 1290168 / 4294967296 * 3329 := by
    rw [barr, BitVec.toInt_sub, BitVec.toInt_mul, BitVec.toInt_ofInt, show (3329#32).toInt = 3329 from rfl,
      Int.sub_bmod_bmod, Int.shiftRight_eq_div_pow, show 2 * x.toInt * 645084 = x.toInt * 1290168 by omega_using []]
    rw [Int.sub_bmod, Int.bmod_mul_bmod, ← Int.sub_bmod]
    exact bmod32_id (by omega_using [h]) (by omega_using [h])
  rw [e]
  refine ⟨?_, ?_, ?_⟩ <;> omega_using [h]

/-- The low half of a small word. -/
theorem rep_low {x : BitVec 32} {a : Zq} (h : -225 ≤ x.toInt ∧ x.toInt ≤ 3553) (hx : x.toInt % 3329 = (a.val : Int)) :
    Rep (x.extractLsb' 0 16) a (-225) 3553 := by
  have e : (x.extractLsb' 0 16).toInt = x.toInt := by
    rw [show x.extractLsb' 0 16 = x.setWidth 16 from BitVec.eq_of_toNat_eq (by simp), BitVec.toInt_setWidth, BitVec.toInt_eq_toNat_bmod]
    have := BitVec.toInt_eq_toNat_bmod x
    have k : (x.toNat : Int).bmod (2 ^ 16) = x.toInt.bmod (2 ^ 16) := by
      rw [this, Int.bmod_bmod_of_dvd (by decide)]
    rw [k, ← this]
    exact Int.bmod_eq_of_le (m := 65536) (by omega_using [h]) (by omega_using [h])
  exact ⟨by rw [e]; exact h.1, by rw [e]; exact h.2, by rw [e]; exact hx⟩

/-- A pair of coefficients of the result, from its sums and `γ`. -/
theorem WSum.finish {x y z g : BitVec 32} {n i : Nat} {P : Poly} (h : WSum x y z n P i) (hn : n ≤ 4)
    (hg : g = BitVec.ofNat 32 (gamma i).val) :
    Rep ((barr (x + barr y * g)).extractLsb' 0 16) (P[2 * i]!) (-225) 3553 ∧
    Rep ((barr z).extractLsb' 0 16) (P[2 * i + 1]!) (-225) 3553 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have gl : (gamma i).val < 3329 := (gamma i).isLt
  have hg' : g.toInt = ((gamma i).val : Int) := by
    rw [hg, BitVec.toInt_ofNat', bmod32_id (by omega_using []) (by omega_using [gl])]
  obtain ⟨b1, b2, b3⟩ := barr_toInt (x := y) (by omega_using [h2, hn])
  obtain ⟨c1, c2, c3⟩ := barr_toInt (x := z) (by omega_using [h3, hn])
  have hp : ((barr y).toInt * g.toInt).natAbs ≤ 3553 * 3328 := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul (by omega_using [b1, b2]) (by omega_using [hg', gl])
  have e : (x + barr y * g).toInt = x.toInt + (barr y).toInt * g.toInt := by
    rw [BitVec.toInt_add, BitVec.toInt_mul, Int.add_bmod_bmod]
    exact bmod32_id (by omega_using [hp, h1, hn]) (by omega_using [hp, h1, hn])
  obtain ⟨d1, d2, d3⟩ := barr_toInt (x := x + barr y * g) (by omega_using [e, hp, h1, hn])
  refine ⟨rep_low ⟨d1, d2⟩ ?_, rep_low ⟨c1, c2⟩ (c3.trans h5)⟩
  have k : (barr y).toInt * g.toInt % 3329 = y.toInt * ((gamma i).val : Int) % 3329 := by
    rw [Int.mul_emod, b3, hg', ← Int.mul_emod]
  rw [d3, ← h4, e]
  omega_using [k]

/-! ## The dot product -/

abbrev clob : List Reg := [.x0,.x1,.x2,.x3,.x9,.x10,.x11,.x12]

def polySum (terms : List (Nat × Nat)) (F G : (Nat × Nat) → Poly) (P : Poly := zero) : Poly :=
  terms.foldl (fun p fg => add p (multiplyNTTs (F fg) (G fg))) P

def loads : List Instr := [.ldrq .v0 .x1 0, .ldrq .v1 .x1 16, .ldrq .v4 .x2 0, .ldrq .v5 .x2 16]

theorem loads_ok {rest : List Instr} {s : State} {Q : State → Prop}
    (hf : ∀ i < 2, InRegions (s.rd ++ s.wr) (s.gpr .x1 + BitVec.ofNat 64 (16*i)) 16)
    (hg : ∀ i < 2, InRegions (s.rd ++ s.wr) (s.gpr .x2 + BitVec.ofNat 64 (16*i)) 16)
    (k : ∀ s', VChg [.v0, .v1, .v4, .v5] s s' →
      s'.v .v0 = s.mem.read (s.gpr .x1) 16 →
      s'.v .v1 = s.mem.read (s.gpr .x1 + BitVec.ofNat 64 16) 16 →
      s'.v .v4 = s.mem.read (s.gpr .x2) 16 →
      s'.v .v5 = s.mem.read (s.gpr .x2 + BitVec.ofNat 64 16) 16 →
      WP isa (.block rest) s' Q) :
    WP isa (.block (loads ++ rest)) s Q := by
  simp only [loads, List.cons_append, List.nil_append]
  refine wp_ldrq (by decide) rfl (hf 0 (by decide)) fun s₁ h₁ => ?_
  refine wp_ldrq (by decide) rfl (by rw [h₁.rd, h₁.wr, h₁.gpr]; exact hf 1 (by decide)) fun s₂ h₂ => ?_
  refine wp_ldrq (by decide) rfl (by rw [h₂.rd, h₂.wr, h₁.rd, h₁.wr, h₂.gpr, h₁.gpr]; exact hg 0 (by decide)) fun s₃ h₃ => ?_
  refine wp_ldrq (by decide) rfl (by rw [h₃.rd, h₃.wr, h₂.rd, h₂.wr, h₁.rd, h₁.wr, h₃.gpr, h₂.gpr, h₁.gpr]; exact hg 1 (by decide)) fun s₄ h₄ => ?_
  refine k s₄ (((h₁.chg.trans h₂.chg).trans h₃.chg).trans h₄.chg).mono ?_ ?_ ?_ ?_
  · rw [h₄.get .v0, h₃.get .v0, h₂.get .v0, h₁.v]; simp only [BitVec.add_zero]
  · rw [h₄.get .v1, h₃.get .v1, h₂.v, h₁.mem, h₁.gpr]
  · rw [h₄.get .v4, h₃.v, h₂.mem, h₁.mem, h₂.gpr, h₁.gpr]; simp only [BitVec.add_zero]
  · rw [h₄.v, h₃.mem, h₂.mem, h₁.mem, h₃.gpr, h₂.gpr, h₁.gpr]

theorem only_vchg {s s' : State} {rs : List VReg} (h : VChg rs s s')
    (hp : ∀ r ∈ preservedV, r ∉ rs := by decide +kernel) : Only [] s s' :=
  ⟨fun _ _ => congrFun h.gpr _, h.mem, h.rd, h.wr, h.sp,
    fun r hr => by rw [h.get r (hp r hr)]⟩

end VG.Proof.MlKem.AArch64.Dot

/-! ## The table of `γ` -/

namespace VG.Proof.MlKem.AArch64.Ntt16.Readonly
open VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.Ntt16
open VG.Impl.MlKem.AArch64.Ntt16.Readonly

theorem gamma_length : (words 32 gammaTable).length = 64 := by lit_decide

theorem gamma_low : ∀ i < 64,
    ((words 32 gammaTable).getD i 0).extractLsb' 0 32 = BitVec.ofNat 32 (gammaTable.getD (2*i) 0) := by lit_decide

theorem gamma_high : ∀ i < 64,
    ((words 32 gammaTable).getD i 0).extractLsb' 32 32 = BitVec.ofNat 32 (gammaTable.getD (2*i+1) 0) := by lit_decide

end VG.Proof.MlKem.AArch64.Ntt16.Readonly

namespace VG.Proof.MlKem.AArch64.Dot
open VG VG.AArch64 VG.Spec.MlKem VG.Proof.MlKem
open VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.Ntt16.Readonly

/-- The emitted readonly gamma artifact, as its 64 doublewords. -/
def GammaArtifact (m : Mem) (p : Addr) : Prop :=
  ∀ i < 64, m.readW (p+BitVec.ofNat 64 (8*i)) 64 = (words 32 gammaTable).getD i 0

theorem GammaArtifact.word {m : Mem} {p : Addr} (h : GammaArtifact m p)
    {k : Nat} (hk : k < 128) :
    m.readW (p+BitVec.ofNat 64 (4*k)) 32 = BitVec.ofNat 32 ((gamma k).val) := by
  have hi : k/2 < 64 := by omega_using [hk]
  have hv := h (k/2) hi
  have hr : k%2=0 ∨ k%2=1 := by omega_using []
  have hg : gammaTable.getD k 0 = (gamma k).val := by
    rw [gammaTable_eq,gammas_getD hk]
  rw [←hg]
  rcases hr with hr | hr
  · have he : k=2*(k/2) := by omega_using [hr]
    have hx := congrArg (fun v : BitVec 64 => v.extractLsb' 0 32) hv
    rw [readW64_lo,Ntt16.Readonly.gamma_low _ hi] at hx
    simpa only [show 8*(k/2)=4*k by omega_using [hr],←he] using hx
  · have he : k=2*(k/2)+1 := by omega_using [hr]
    have hx := congrArg (fun v : BitVec 64 => v.extractLsb' 32 32) hv
    rw [readW64_hi,Ntt16.Readonly.gamma_high _ hi,BitVec.add_assoc,
      ←BitVec.ofNat_add (8*(k/2)) 4] at hx
    simpa only [show 8*(k/2)+4=4*k by omega_using [hr],←he] using hx

/-- Four of them. -/
theorem GammaArtifact.vword {m : Mem} {p : Addr} (h : GammaArtifact m p) {j : Nat} (hj : j + 4 ≤ 128) {e : Nat} (he : e < 4) :
    vword (m.read (p + BitVec.ofNat 64 (4 * j)) 16) e = BitVec.ofNat 32 (gamma (j + e)).val := by
  have l := lanes_coeffs (m := m) (p := p) (j := j) (A := fun e => (m.readW (p + BitVec.ofNat 64 (4 * (j + e))) 32).toNat)
    (fun e _ => rfl) e he
  exact (BitVec.eq_of_toNat_eq l).trans (h.word (by omega_using [hj, he]))

end VG.Proof.MlKem.AArch64.Dot
