module

import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Ntt
public import VerifiedGarbage.Proof.Framework.X86_64.Mxcsr
public import VerifiedGarbage.Proof.MlKem.X86_64.VMxcsr
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.VMem
import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Mxcsr
public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Montgomery
public import VerifiedGarbage.Proof.MlDsa.Arith.Ntt
public import VerifiedGarbage.Proof.MlDsa.Arith.Lazy
public import VerifiedGarbage.Proof.MlDsa.Arith.Representation
public import VerifiedGarbage.Proof.MlDsa.Arith.Mont
public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Avx2
public import VerifiedGarbage.Proof.MlDsa.Arith.Mem
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Basic
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.VLanes
public import VerifiedGarbage.Proof.MlKem.X86_64.YLanes

/-!
# ML-DSA on x86-64: coefficients as signed doublewords

Between the layers of the transforms with AVX2 and AVX-512 (`ShoupAvx2.lean`,
`Avx512.lean`) a coefficient is a signed doubleword that is not reduced:
`Below b` bounds it by `b q`, `residue` is what it stands for modulo `q`, and
`Rel b` states both for a polynomial. Here are their arithmetic, the vector
instructions that compute with them, and the frame that the transforms share
(`ymx_correct`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.Arith.Lazy
open VG.Spec.MlDsa (q Zq)
open VG.Proof.MlDsa.Arith

/-! ## Products and residues -/

/-- `pmuldq` on a pair of doublewords. -/
def mulS (a b : BitVec 32) : BitVec 64 := a.signExtend 64 * b.signExtend 64

theorem se_toInt (x : BitVec 32) : (x.signExtend 64).toInt = x.toInt :=
  BitVec.toInt_signExtend_of_le (by decide)

theorem mulS_toInt (a b : BitVec 32) : (mulS a b).toInt = a.toInt * b.toInt := by
  rw [mulS, BitVec.toInt_mul, se_toInt, se_toInt]
  have ha := BitVec.le_toInt a; have ha' := BitVec.toInt_lt (x := a)
  have hb := BitVec.le_toInt b; have hb' := BitVec.toInt_lt (x := b)
  have h := Int.natAbs_mul a.toInt b.toInt
  have : a.toInt.natAbs * b.toInt.natAbs ≤ 2147483648 * 2147483648 := Nat.mul_le_mul (by omega) (by omega)
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

/-- An integer modulo `q`. -/
def toZq (i : Int) : Zq := ⟨(i % 8380417).toNat, by change _ < 8380417; omega⟩

theorem toZq_add (a b : Int) : toZq (a + b) = toZq a + toZq b := by
  apply Fin.ext; rw [Fin.val_add]; change _ = ((a % 8380417).toNat + (b % 8380417).toNat) % 8380417
  change ((a + b) % 8380417).toNat = _; omega

theorem toZq_sub (a b : Int) : toZq (a - b) = toZq a - toZq b := by
  apply Fin.ext; rw [Fin.val_sub]
  change ((a - b) % 8380417).toNat = (8380417 - (b % 8380417).toNat + (a % 8380417).toNat) % 8380417; omega

theorem toZq_mul (a : Int) (z : Zq) : toZq (a * z.val) = z * toZq a := by
  apply Fin.ext; rw [Fin.val_mul]
  change ((a * z.val) % 8380417).toNat = (z.val * (a % 8380417).toNat) % 8380417
  have h : (a * (z.val : Int)) % 8380417 = ((z.val : Int) * (a % 8380417)) % 8380417 := by
    rw [Int.mul_comm, Int.mul_emod, Int.mul_emod (z.val : Int) (a % 8380417), Int.emod_emod]
  rw [h]
  have h' : (z.val : Int) * (a % 8380417) = ((z.val * (a % 8380417).toNat : Nat) : Int) := by
    rw [Int.natCast_mul, Int.toNat_of_nonneg (by omega)]
  rw [h']; omega

/-- A coefficient as a doubleword, and back. -/
def bv (x : Word) : BitVec 32 := BitVec.ofNat 32 x.val

def ofBv (b : BitVec 32) : Word := ⟨b.toNat, b.isLt⟩

theorem bv_toNat (x : Word) : (bv x).toNat = x.val := by
  rw [bv, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt x.isLt

theorem bv_ofBv (b : BitVec 32) : bv (ofBv b) = b := BitVec.eq_of_toNat_eq (bv_toNat _)

/-- The signed value of a coefficient. -/
def sval (x : Word) : Int := (bv x).toInt

theorem sval_eq (x : Word) : sval x = (((x.val + 2147483648) % 4294967296 : Nat) : Int) - 2147483648 := by
  have := x.isLt
  rw [sval, BitVec.toInt_eq_toNat_cond, bv_toNat]
  split <;> omega

def residue (x : Word) : Zq := toZq (sval x)

theorem residue_val (x : Word) : (residue x).val = (sval x % 8380417).toNat := rfl

/-- A coefficient in `(-b q, b q)`. -/
def Below (b : Nat) (x : Word) : Prop := -(b * 8380417 : Int) < sval x ∧ sval x < b * 8380417

theorem sval_add {x y : Word} (h : -2147483648 ≤ sval x + sval y) (h' : sval x + sval y < 2147483648) :
    sval (x + y) = sval x + sval y := by
  rw [sval_eq, Fin.val_add]; rw [sval_eq, sval_eq] at h h' ⊢; have := x.isLt; have := y.isLt; omega

theorem sval_sub {x y : Word} (h : -2147483648 ≤ sval x - sval y) (h' : sval x - sval y < 2147483648) :
    sval (x - y) = sval x - sval y := by
  rw [sval_eq, Fin.val_sub]; rw [sval_eq, sval_eq] at h h' ⊢; have := x.isLt; have := y.isLt; omega

/-! ## Reductions -/

/-- `d - q` if it is not negative, as `psubd` and `pminud` compute it. -/
def csubS (r : BitVec 32) : BitVec 32 := if r.ult (r - 8380417#32) then r else r - 8380417#32

theorem csubS_toNat {r : BitVec 32} (h : r.toNat < 2 * 8380417) : (csubS r).toNat = r.toNat % 8380417 := by
  have hs : (r - 8380417#32).toNat = (r.toNat + 4286586879) % 4294967296 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  unfold csubS
  split
  · rename_i hc; rw [BitVec.ult, decide_eq_true_eq, hs] at hc; omega
  · rename_i hc; rw [BitVec.ult, decide_eq_true_eq, hs] at hc; rw [hs]; omega

/-- `r + q` where that is less than `r`, as `paddd` and `pminud` compute it. -/
def caddS (r : BitVec 32) : BitVec 32 := if r.ult (r + 8380417#32) then r else r + 8380417#32

end VG.Proof.MlDsa.Arith.Lazy

namespace VG.Proof.MlDsa.X86_64.Arith.Lazy
open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Arith
open VG.Proof.MlDsa.Arith hiding bfly blockN layF
open VG.Proof.MlDsa.Arith.Lazy
open VG.Proof.MlDsa (coeffAt)
open VG.Proof.MlDsa.Arith.Representation (Form signedPolyAt_get)
open VG.Spec.MlDsa (q Zq n)

/-! ## Polynomials -/

/-- `F` is `f` modulo `q`, with coefficients in `(-b q, b q)`. -/
def Rel (b : Nat) (F : Poly) (f : VG.Spec.MlDsa.Poly) : Prop :=
  ∀ i < 256, Below b F[i]! ∧ residue F[i]! = f[i]!

/-- The stored doublewords of a polynomial. -/
def raw (m : VG.Mem) (p : Addr) : Poly := Vector.ofFn fun i => ofBv (coeffAt m p i.val)

theorem raw_bv (m : VG.Mem) (p : Addr) {i : Nat} (hi : i < 256) : coeffAt m p i = bv (raw m p)[i]! := by
  rw [getElem!_pos (raw m p) i hi, raw, Vector.getElem_ofFn, bv_ofBv]

theorem ofInt_eq (x : Int) : VG.Spec.MlDsa.ofInt x = toZq x := by
  apply Fin.ext
  change (x % 8380417).toNat % 8380417 = (x % 8380417).toNat
  omega

/-- Signed coefficients in memory. -/
theorem raw_signed {b : Nat} {m : VG.Mem} {p : Addr} (h : (Form.signed b).Ok m p) :
    Rel b (raw m p) ((Form.signed b).val m p) := by
  intro i hi
  have e : sval (raw m p)[i]! = (coeffAt m p i).toInt := by rw [sval, ← raw_bv m p hi]
  have hb : -((b : Int) * (q : Int)) < (coeffAt m p i).toInt ∧ (coeffAt m p i).toInt < (b : Int) * (q : Int) := h i hi
  have hq : (q : Int) = 8380417 := by decide
  refine ⟨by rw [Below, e, ← hq]; exact hb, ?_⟩
  rw [residue, e, ← ofInt_eq]
  exact (signedPolyAt_get m p hi).symm

/-- Canonical ones. -/
theorem raw_canonical {m : VG.Mem} {p : Addr} (h : Form.canonical.Ok m p) :
    Rel 1 (raw m p) (Form.canonical.val m p) := by
  obtain ⟨h1, h2⟩ := Form.of_polyIs (.signed (1 : Nat)) (fun b hb => by cases hb; decide) ⟨h, rfl⟩
  have h3 := raw_signed h1
  rw [h2] at h3
  exact h3

/-- What a transform stores without reducing it. -/
theorem signed_of_rel {b : Nat} {F : Poly} {f : VG.Spec.MlDsa.Poly} (hF : Rel b F f) {m : VG.Mem} {p : Addr}
    (h : ∀ i < 256, coeffAt m p i = bv F[i]!) : (Form.signed b).Is m p f := by
  have hq : (q : Int) = 8380417 := by decide
  refine ⟨fun i hi => by rw [h i hi, hq]; exact (hF i hi).1, ext_getElem! fun i hi => ?_⟩
  refine (signedPolyAt_get m p hi).trans ?_
  rw [h i hi, ofInt_eq, ← (hF i hi).2]
  rfl

/-! ## Vector instructions -/

theorem qword_pmuldq (x y : BitVec 128) {j : Nat} (hj : j < 2) :
    qword (XBinOp.eval .pmuldq x y) j = mulS (dword x (2 * j)) (dword y (2 * j)) := by
  rcases (by omega_using [hj] : j = 0 ∨ j = 1) with rfl | rfl
  · exact qword_app0 _ _
  · exact qword_app1 _ _

theorem dword_psrld (a : BitVec 128) (k : BitVec 8) (hk : k.toNat < 32) {i : Nat} (hi : i < 4) :
    dword (XShiftOp.eval .psrld a k) i = dword a i >>> k.toNat := by
  rcases cases4 hi with rfl | rfl | rfl | rfl <;> simp [XShiftOp.eval, show ¬ 31 < k.toNat by omega_using [hk]]

theorem dword_pminud (a b : BitVec 128) {i : Nat} (hi : i < 4) :
    dword (XBinOp.eval .pminud a b) i = if (dword a i).ult (dword b i) then dword a i else dword b i := by
  rcases cases4 hi with rfl | rfl | rfl | rfl <;> simp [XBinOp.eval]

/-- `psubd` and `pminud` by `q`. -/
def csubVS (r : BitVec 128) : BitVec 128 := XBinOp.eval .pminud r (XBinOp.eval .psubd r qV)

theorem dword_csubVS (r : BitVec 128) {i : Nat} (hi : i < 4) : dword (csubVS r) i = csubS (dword r i) := by
  rw [csubVS, dword_pminud _ _ hi, dword_psubd _ _ hi, dword_qV hi]
  rfl

end VG.Proof.MlDsa.X86_64.Arith.Lazy

namespace VG.Proof.MlDsa.X86_64.Arith
open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Arith
open VG.Proof.MlDsa.Arith
open VG.Proof.MlKem.X86_64 (writesIn writesOnly_of Keep WP.keep gprPreserved_of mxR)
open VG.Spec.MlDsa (Poly)
open VG.Proof.MlDsa.Arith.Representation (Form)

/-! ## The frame of a transform -/

/-- `vg_mldsa_ntt(f = rdi, scratch = rsi)` and `vg_mldsa_inv_ntt`: `f`, in the
form `F`, becomes `t f`, in the form `G`. -/
def transK (F G : Form) (t : Poly → Poly) : Contract isa where
  pre s :=
    s.rd = [] ∧ s.wr = [pR (s.gpr .rdi), pR (s.gpr .rsi)] ∧ (pR (s.gpr .rdi)).Disjoint (pR (s.gpr .rsi)) ∧
    (retR s).Disjoint (pR (s.gpr .rdi)) ∧ (retR s).Disjoint (pR (s.gpr .rsi)) ∧ F.Ok s.mem (s.gpr .rdi)
  post s s' := G.Is s'.mem (s.gpr .rdi) (t (F.val s.mem (s.gpr .rdi)))
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rsp = s₂.gpr .rsp

theorem trans_agree {F G : Form} {t : Poly → Poly} (s₁ s₂ : State) (_ : (transK F G t).pre s₁) (_ : (transK F G t).pre s₂)
    (hp : (transK F G t).pub s₁ s₂) : X86_64.Taint.Agree (X86_64.Taint.ofRegs [.rdi, .rsi, .rsp]) s₁ s₂ :=
  X86_64.Taint.agree_ofRegs fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    exacts [hp.1, hp.2.1, hp.2.2]

/-- A transform in place whose body, run after `noMx_ok`'s prologue, computes
`t` and writes only its two buffers meets the contract and the ABI. -/
theorem ymx_correct {F G : Form} {t : Poly → Poly} {c : Prog isa} (s : State) (hs : (transK F G t).pre s)
    (hctl : ctlOk c = true)
    (hk' : Code.allInstrs (writesIn [.rax, .rcx, .rdx, .r8, .r9, .r11])
      c = true)
    (hl : ∀ s1, Keep [.rax, .r11] s s1 → Frame [mxR (s.gpr .rsi)] s.mem s1.mem →
      WP isa c s1 fun s' => G.Is s'.mem (s.gpr .rdi) (t (F.val s.mem (s.gpr .rdi))) ∧
        Frame [pR (s.gpr .rdi), pR (s.gpr .rsi)] s.mem s'.mem) :
    ∃ tr s', Exec isa c s tr s' ∧
      abiPreserved s s' ∧ (transK F G t).post s s' := by
  have hd : (pR (s.gpr .rdi)).Disjoint (pR (s.gpr .rsi)) := hs.2.2.1
  have hW := noMx_ok hl
  obtain ⟨tr, s', he, ⟨s2, ⟨hP, hf⟩, hf', -⟩, hk⟩ := WP.keep [.rax, .rcx, .rdx, .r8, .r9, .r11] hW (writesOnly_of hk')
  refine ⟨tr, s', he, abiPreserved_of_ctl hctl he (gprPreserved_of hk (by decide)
    (hf.trans (hf'.sub fun r hr => ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩))
    (by simpa using ⟨hs.2.2.2.1, hs.2.2.2.2.1⟩)), ?_⟩
  · rw [List.mem_singleton.mp hr]; exact mx_sub' _
  · exact Form.Is.frame hf' (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact hd.sub_right (mx_sub' _)) hP

end VG.Proof.MlDsa.X86_64.Arith
