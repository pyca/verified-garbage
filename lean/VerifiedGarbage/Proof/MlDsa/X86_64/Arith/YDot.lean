module

public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.DotCore
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.YBase
public import VerifiedGarbage.Proof.MlDsa.Arith.Representation
public import VerifiedGarbage.Proof.Framework.TacticTemplate
public meta import VerifiedGarbage.Proof.Framework.TacticTemplate
public import VerifiedGarbage.Proof.Framework.X86_64.Mxcsr
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.VLay
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.DotCore
import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlKem.X86_64.YNttLay
public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Montgomery
public import VerifiedGarbage.Proof.MlDsa.Arith.Mem
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Basic
public import VerifiedGarbage.Proof.MlKem.X86_64.YLanes
public import VerifiedGarbage.Proof.MlDsa.MontgomeryContract
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Lazy

/-!
# ML-DSA on x86-64: `vg_mldsa_dot{c}_avx2`

Each of the 32 iterations of the loop sums, in each lane, the `c` products
of eight coefficients of `a[j]` and `b[j]` in quadwords (`dotMac`, `macs_ok`)
and reduces them (`dotRed`, `dot_lane`), storing the sums times `2⁻³²`
(`step`), which the inverse NTT with Montgomery scaling cancels
(`Representation.inverse_encode`).
-/

@[expose] public section

/-! ## Signed products and their reduction -/

namespace VG.Proof.MlDsa.X86_64.Arith

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Arith
open VG.Proof.MlDsa.Arith VG.Proof.MlDsa.X86_64.Arith.Lazy
open VG.Proof.MlDsa.Arith.Lazy (toZq toZq_add mulS mulS_toInt)
open VG.Proof.MlKem.X86_64 (XOnly)
open VG.Impl.MlKem.X86_64 (xb xmov)
open VG.Spec.MlDsa (q n Poly Zq zero)
open VG.Proof.MlDsa (montgomeryRInv)

theorem toZq_mulI (a b : Int) : toZq (a * b) = toZq a * toZq b := by
  apply Fin.ext
  rw [Fin.val_mul]
  change (a * b % 8380417).toNat = (a % 8380417).toNat * (b % 8380417).toNat % 8380417
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod, Int.natCast_mul, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)),
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)), Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
  exact Int.mul_emod a b 8380417

/-- `∑_{j < c} A j · B j`, signed. -/
def dsumS (A B : Nat → Int) : Nat → Int
  | 0 => 0
  | c + 1 => dsumS A B c + A c * B c

theorem natAbs_mul_le {x y : Int} {a b : Nat} (hx : x.natAbs < a) (hy : y.natAbs < b) : (x * y).natAbs ≤ a * b := by
  rw [Int.natAbs_mul]; exact Nat.mul_le_mul (Nat.le_of_lt hx) (Nat.le_of_lt hy)

/-- The size of coefficient `j` of a row: of a transform for the first product, and else below `q`. -/
def rowB (j : Nat) : Nat := if j = 0 then 92184587 else 8380417

theorem dsumS_le {A B : Nat → Int} : ∀ {c}, (∀ j < c, (A j).natAbs < rowB j) → (∀ j < c, (B j).natAbs < 92184587) →
    (dsumS A B c).natAbs ≤ (110 + 11 * c) * 70231389093889
  | 0, _, _ => by simp [dsumS]
  | c + 1, hA, hB => by
    obtain h := dsumS_le (c := c) (fun j hj => hA j (by omega_using [hj])) (fun j hj => hB j (by omega_using [hj]))
    obtain h1 := natAbs_mul_le (hA c (by omega_using [])) (hB c (by omega_using []))
    rw [dsumS]
    generalize A c * B c = y at h1 ⊢
    unfold rowB at h1
    split at h1
    · rename_i hc; subst hc; rw [dsumS] at h ⊢; omega
    · omega

theorem dotNTT_getS {f g : Nat → Poly} {A B : Nat → Int} {i : Nat} (hi : i < n) :
    ∀ {c : Nat}, (∀ j < c, (f j)[i]! = toZq (A j)) → (∀ j < c, (g j)[i]! = toZq (B j)) →
      (Proof.MlDsa.dotNTT f g c)[i]! = toZq (dsumS A B c)
  | 0, _, _ => by
    show zero[i]! = _
    rw [getElem!_eq zero hi]
    simp only [zero, Vector.getElem_replicate]
    rfl
  | c + 1, hf, hg => by
    rw [dotNTT_succ, add_get _ _ hi, mul_get _ _ hi, dotNTT_getS hi (fun j hj => hf j (by omega_using [hj]))
      (fun j hj => hg j (by omega_using [hj])), hf c (by omega_using []), hg c (by omega_using []), dsumS, toZq_add, toZq_mulI]

/-- The signed products of the even doublewords of `a` and `b` added to `acc`. -/
def macES (acc a b : BitVec 128) : BitVec 128 := XBinOp.eval .paddq acc (XBinOp.eval .pmuldq a b)

/-- Those of the odd doublewords. -/
def macOS (acc a b : BitVec 128) : BitVec 128 :=
  XBinOp.eval .paddq acc (XBinOp.eval .pmuldq (shufDwords a 0xF5) (shufDwords b 0xF5))

theorem mulS_ofInt (a b : BitVec 32) : mulS a b = BitVec.ofInt 64 (a.toInt * b.toInt) := by
  rw [← mulS_toInt, BitVec.ofInt_toInt]

theorem qword_macES {acc a b : BitVec 128} {k : Nat} (hk : k < 2) {S : Int} (h : qword acc k = BitVec.ofInt 64 S) :
    qword (macES acc a b) k = BitVec.ofInt 64 (S + (dword a (2 * k)).toInt * (dword b (2 * k)).toInt) := by
  rw [macES, qword_paddq _ _ hk, qword_pmuldq _ _ hk, mulS_ofInt, h, BitVec.ofInt_add]

theorem qword_macOS {acc a b : BitVec 128} {k : Nat} (hk : k < 2) {S : Int} (h : qword acc k = BitVec.ofInt 64 S) :
    qword (macOS acc a b) k = BitVec.ofInt 64 (S + (dword a (2 * k + 1)).toInt * (dword b (2 * k + 1)).toInt) := by
  rw [macOS, qword_paddq _ _ hk, qword_pmuldq _ _ hk, dword_odd _ hk, dword_odd _ hk, mulS_ofInt, h, BitVec.ofInt_add]

/-- The quadwords of `x` plus the signed `m · q` (`redcS`). -/
def redcSV (x : BitVec 128) : BitVec 128 :=
  XBinOp.eval .paddq x (XBinOp.eval .pmuldq (XBinOp.eval .pmuludq x qinvV) qV)

/-- `dotRedS`'s merge of the reductions of `e` (even) and `o` (odd). -/
def redVS (e o : BitVec 128) : BitVec 128 := XBinOp.eval .por (XShiftOp.eval .psrlq (redcSV e) 32) (redcSV o)

theorem dotOpS_ok (s : State) : ∀ j,
    WP isa (.block (dotOpS j)) s fun s' => s'.xmm .xmm5 = macES (acc j (s.xmm .xmm5)) (s.xmm .xmm0) (s.xmm .xmm1) ∧
      s'.xmm .xmm6 = macOS (acc j (s.xmm .xmm6)) (s.xmm .xmm0) (s.xmm .xmm1) ∧
      XOnly [.xmm0, .xmm1, .xmm2, .xmm3, .xmm5, .xmm6] s s'
  | 0 => by
    simp only [dotOpS, dotFstS, xmov, xb, acc, macES, macOS, zero_paddq]
    vrun [eval_movdqa]
    exact ⟨trivial, trivial, by xonly⟩
  | _ + 1 => by
    simp only [dotOpS, dotMacS, xb, acc]
    vrun
    exact ⟨rfl, rfl, by xonly⟩

theorem dotRedS_ok {s : State} (hc : VConsts s) :
    WP isa (.block dotRedS) s fun s' => s'.xmm .xmm5 = redVS (s.xmm .xmm5) (s.xmm .xmm6) ∧
      XOnly [.xmm2, .xmm5, .xmm6] s s' := by
  simp only [dotRedS, redcS, xmov, xb, List.cons_append, List.nil_append]
  vrun [eval_movdqa]
  rw [hc.q, hc.qinv]
  exact ⟨rfl, by xonly⟩

/-- What the signed reduction of a sum `S` leaves in a quadword `y`. -/
structure RedS (S : Int) (y : BitVec 64) : Prop where
  lo : y.extractLsb' 0 32 = 0
  lt : (y.extractLsb' 32 32).toInt.natAbs < 8380417
  eq : toZq (y.extractLsb' 32 32).toInt = toZq S * montgomeryRInv

theorem redcSV_ok {x : BitVec 128} {k : Nat} (hk : k < 2) {S : Int} (hx : qword x k = BitVec.ofInt 64 S)
    (hS : S.natAbs ≤ 198 * 70231389093889) : RedS S (qword (redcSV x) k) := by
  obtain ⟨m, hm, e⟩ : ∃ m : BitVec 32, m.toNat = montM (qword x k).toNat ∧ qword (redcSV x) k = qword x k + mulS m 8380417#32 := by
    refine ⟨dword (XBinOp.eval .pmuludq x qinvV) (2 * k), ?_, ?_⟩
    · rw [dword_lo, qword_pmuludq _ _ hk, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_mul, lo32_toNat,
        lo32_qword_qinvV hk, montM, Nat.mod_mod_of_dvd _ (by decide)]
    · rw [redcSV, qword_paddq _ _ hk, qword_pmuldq _ _ hk, dword_qV (by omega_using [hk])]; rfl
  obtain h1 := mont_mul (qword x k).toNat
  rw [← hm, q_eq] at h1
  rw [e]
  generalize qword x k = u at hx h1
  obtain hu : u.toInt = S := by
    rw [hx, BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
  obtain hmu : (mulS m 8380417#32).toInt = m.toInt * 8380417 := by rw [mulS_toInt]; rfl
  obtain m1 := BitVec.le_toInt m
  obtain m2 := BitVec.toInt_lt (x := m)
  obtain m3 := BitVec.toInt_eq_toNat_cond m
  obtain hy : (u + mulS m 8380417#32).toInt = S + m.toInt * 8380417 := by
    rw [BitVec.toInt_add, hu, hmu, Int.bmod_eq_of_le (by omega) (by omega)]
  generalize u + mulS m 8380417#32 = y at hy
  generalize hc : mont u.toNat = c at h1
  obtain ⟨d, hd⟩ : ∃ d : Int, S + m.toInt * 8380417 = d * 4294967296 := by
    obtain u3 := BitVec.toInt_eq_toNat_cond u
    refine ⟨(S + m.toInt * 8380417) / 4294967296, ?_⟩
    omega
  rw [hd] at hy
  obtain y3 := BitVec.toInt_eq_toNat_cond y
  obtain y4 := y.isLt
  obtain hh : (y.extractLsb' 32 32).toInt = d := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    omega
  refine ⟨BitVec.eq_of_toNat_eq ?_, by rw [hh]; omega, ?_⟩
  · rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    change _ = 0
    omega
  · obtain hz : toZq (S + m.toInt * 8380417) = toZq S := Fin.ext (congrArg Int.toNat (Int.add_mul_emod_self_right ..))
    obtain hr : toZq 4294967296 * montgomeryRInv = 1 := by decide +kernel
    rw [hh, ← hz, hd, toZq_mulI, Fin.mul_assoc, hr, Fin.mul_one]

/-- A sum of at most eight products, times `2⁻³²`, in `(-q, q)`: each
doubleword of `dotRedS`'s result from the sums in the quadwords. -/
theorem dot_laneS {e o : BitVec 128} {A B : Nat → Nat → Int} {c : Nat} (hc : c ≤ 8)
    (hA : ∀ j < c, ∀ i < 4, (A j i).natAbs < rowB j) (hB : ∀ j < c, ∀ i < 4, (B j i).natAbs < 92184587)
    (he : ∀ k < 2, qword e k = BitVec.ofInt 64 (dsumS (fun j => A j (2 * k)) (fun j => B j (2 * k)) c))
    (ho : ∀ k < 2, qword o k = BitVec.ofInt 64 (dsumS (fun j => A j (2 * k + 1)) (fun j => B j (2 * k + 1)) c))
    {i : Nat} (hi : i < 4) :
    (dword (redVS e o) i).toInt.natAbs < 8380417 ∧
      toZq (dword (redVS e o) i).toInt = toZq (dsumS (fun j => A j i) (fun j => B j i) c) * montgomeryRInv := by
  obtain hb : ∀ i < 4, (dsumS (fun j => A j i) (fun j => B j i) c).natAbs ≤ 198 * 70231389093889 := fun i hi => by
    obtain h := dsumS_le (A := fun j => A j i) (B := fun j => B j i) (fun j hj => hA j hj i hi) (fun j hj => hB j hj i hi)
    omega
  obtain ⟨k, hk, rfl | rfl⟩ : ∃ k < 2, i = 2 * k ∨ i = 2 * k + 1 := ⟨i / 2, by omega_using [hi], by omega_using []⟩
  all_goals
    obtain re := redcSV_ok hk (he k hk) (hb _ (by omega_using [hk]))
    obtain ro := redcSV_ok hk (ho k hk) (hb _ (by omega_using [hk]))
  · obtain h : dword (redVS e o) (2 * k) = (qword (redcSV e) k).extractLsb' 32 32 := by
      apply BitVec.eq_of_toNat_eq
      rw [redVS, dword_por, dword_lo, dword_lo, qword_psrlq32 _ hk, ro.lo, or_zero_toNat, lo_shr32]
    rw [h]; exact ⟨re.lt, re.eq⟩
  · obtain h : dword (redVS e o) (2 * k + 1) = (qword (redcSV o) k).extractLsb' 32 32 := by
      apply BitVec.eq_of_toNat_eq
      rw [redVS, dword_por, dword_hi, dword_hi, qword_psrlq32 _ hk, hi_shr32, zero_or_toNat]
    rw [h]; exact ⟨ro.lt, ro.eq⟩

/-- Coefficient `k` of polynomial `j` of the family at `p`, signed. -/
def famS (m : VG.Mem) (p : Addr) (j k : Nat) : Int := (coeffAt m (p + BitVec.ofNat 64 (1024 * j)) k).toInt

theorem rowB_of {m : VG.Mem} {p : Addr} {j : Nat} (h : (Representation.row true j).Ok m (p + BitVec.ofNat 64 (1024 * j)))
    {k : Nat} (hk : k < 256) : (famS m p j k).natAbs < rowB j := by
  obtain hq : (q : Int) = 8380417 := by decide
  unfold Representation.row at h
  unfold rowB
  split at h <;> rename_i hj
  · rw [ite_eq_left hj]
    obtain h1 : -((11 : Int) * (q : Int)) < famS m p j k ∧ famS m p j k < (11 : Int) * (q : Int) := h k hk
    rw [hq] at h1; omega
  · rw [ite_eq_right hj]
    obtain h1 : -((1 : Int) * (q : Int)) < famS m p j k ∧ famS m p j k < (1 : Int) * (q : Int) := h k hk
    rw [hq] at h1; omega

theorem hatB_of {m : VG.Mem} {p : Addr} {j : Nat} (h : (Representation.hat true).Ok m (p + BitVec.ofNat 64 (1024 * j)))
    {k : Nat} (hk : k < 256) : (famS m p j k).natAbs < 92184587 := by
  obtain hq : (q : Int) = 8380417 := by decide
  obtain h1 : -((11 : Int) * (q : Int)) < famS m p j k ∧ famS m p j k < (11 : Int) * (q : Int) := h k hk
  rw [hq] at h1; omega

/-- Coefficient `k` of the result: the sum of the products, times `2⁻³²`. -/
def dotOut (m : VG.Mem) (a b : Addr) (c k : Nat) : Zq :=
  toZq (dsumS (fun j => famS m a j k) (fun j => famS m b j k) c) * montgomeryRInv

/-- The coefficient `x` is that coefficient, below `q` in size. -/
def IsOut (x : BitVec 32) (y : Zq) : Prop := x.toInt.natAbs < 8380417 ∧ toZq x.toInt = y

/-- The result: the sums times `2⁻³²`, which the inverse transform's factor cancels. -/
theorem dotOut_is {m₀ m m' : VG.Mem} {o a b : Addr} {c : Nat} (hm : m₀ = m)
    (h : ∀ k < 256, IsOut (coeffAt m' o k) (dotOut m₀ a b c k)) :
    (Representation.sum true).Is m' o (Representation.encode true (Proof.MlDsa.dotNTT
      (fun j => (Representation.row true j).val m (a + BitVec.ofNat 64 (1024 * j)))
      (fun j => (Representation.hat true).val m (b + BitVec.ofNat 64 (1024 * j))) c)) := by
  subst hm
  obtain hq : (q : Int) = 8380417 := by decide
  refine ⟨fun k hk => ?_, ext_getElem! fun k hk => ?_⟩
  · obtain h1 := (h k hk).1
    rw [hq]; omega
  · refine (Representation.signedPolyAt_get m' o hk).trans ?_
    change _ = (Montgomery.scale montgomeryRInv _)[k]!
    rw [ofInt_eq, (h k hk).2, Montgomery.scale_get, dotNTT_getS (f := fun j => (Representation.row true j).val m₀ (a + BitVec.ofNat 64 (1024 * j)))
      (g := fun j => (Representation.hat true).val m₀ (b + BitVec.ofNat 64 (1024 * j)))
      (A := fun j => famS m₀ a j k) (B := fun j => famS m₀ b j k) hk
      (fun j _ => ?_) (fun j _ => (Representation.signedPolyAt_get _ _ hk).trans (ofInt_eq _))]
    · rfl
    · obtain hr : (Representation.row true j).val m₀ (a + BitVec.ofNat 64 (1024 * j)) =
          Proof.MlDsa.signedPolyAt m₀ (a + BitVec.ofNat 64 (1024 * j)) := by
        unfold Representation.row; split <;> rfl
      simp only [hr]
      exact (Representation.signedPolyAt_get _ _ hk).trans (ofInt_eq _)

end VG.Proof.MlDsa.X86_64.Arith

namespace VG.Proof.MlDsa.X86_64.Arith.YDot

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Arith
open VG.Proof.MlDsa.Arith
open VG.Proof.MlDsa.X86_64.Arith
open VG.Proof.MlKem.X86_64 (writesIn writesOnly_of Keep XOnly YOnly ylanes yld_ok yconst_ok WP.keep writesOnly
  gprPreserved_of ifp ifn GOnly wp_rcxLoopY add_ofNat_zero lane_setReg lane_setFlags sx32 State.setMem_ymm
  mxR)
open VG.Impl.MlKem.X86_64 (xb xmov toY yconst rcxLoop)
open VG.Spec.MlDsa (q n Poly Zq)
open VG.Proof.MlDsa (coeffAt polyAt Reduced PolyIs montgomeryRInv)

/-- `YConsts` after code that changed the vector registers `rs` only, then
nothing in them. -/
theorem ylanes_gpr {s s' : State} (h : ∀ r l, s'.lane r l = s.lane r l) {rs : List XReg} {s₀ : State}
    (o : YOnly rs s₀ s) (hc : YConsts s₀) (h14 : XReg.xmm14 ∉ rs) (h15 : XReg.xmm15 ∉ rs) : YConsts s' :=
  fun l hl => ⟨by rw [State.proj_xmm, h]; exact (yonly_yconsts o hc h14 h15 l hl).q,
    by rw [State.proj_xmm, h]; exact (yonly_yconsts o hc h14 h15 l hl).qinv⟩

theorem lane_dotOp : ∀ j, laneSseBlock (toY (dotOpS j)) = some (dotOpS j)
  | 0 => by decide +kernel
  | _ + 1 => (by decide +kernel : laneSseBlock (toY dotMacS) = some dotMacS)

theorem lane_dotRed : laneSseBlock (toY dotRedS) = some dotRedS := by
  decide +kernel

/-- The sums of the first `n` products of the eight coefficients `Av j t`,
`Bv j t` (`t < 8`) in the quadwords of the lanes of `ymm5` (even `t`) and
`ymm6` (odd), or for `n = 0` anything. -/
def AccOk (s : State) (Av Bv : Nat → Nat → Int) (n : Nat) : Prop :=
  ∀ l < 2, ∀ k < 2,
    qword (acc n (s.lane .xmm5 l)) k = BitVec.ofInt 64 (dsumS (fun j => Av j (4 * l + 2 * k)) (fun j => Bv j (4 * l + 2 * k)) n) ∧
    qword (acc n (s.lane .xmm6 l)) k = BitVec.ofInt 64 (dsumS (fun j => Av j (4 * l + 2 * k + 1)) (fun j => Bv j (4 * l + 2 * k + 1)) n)

/-- The first `n` products. -/
theorem macs_ok {c : Nat} {Av Bv : Nat → Nat → Int} {s : State}
    (hr : ∀ j < c, InRegions (s.rd ++ s.wr) (s.gpr .r10 + BitVec.ofNat 64 (1024 * j)) 32)
    (hr' : ∀ j < c, InRegions (s.rd ++ s.wr) (s.gpr .rdx + BitVec.ofNat 64 (1024 * j)) 32)
    (ha : ∀ j < c, ∀ l < 2, ∀ e < 4, (dword (s.mem.readW (s.gpr .r10 + BitVec.ofNat 64 (1024 * j) +
      BitVec.ofNat 64 (16 * l)) 128) e).toInt = Av j (4 * l + e))
    (hb : ∀ j < c, ∀ l < 2, ∀ e < 4, (dword (s.mem.readW (s.gpr .rdx + BitVec.ofNat 64 (1024 * j) +
      BitVec.ofNat 64 (16 * l)) 128) e).toInt = Bv j (4 * l + e)) :
    ∀ n ≤ c, WP isa (.block ((List.range n).flatMap fun j => dotLoads j ++ toY (dotOpS j))) s fun s' =>
      AccOk s' Av Bv n ∧ YOnly [.xmm0, .xmm1, .xmm2, .xmm3, .xmm5, .xmm6] s s'
  | 0, _ => by
    simp only [List.range_zero, List.flatMap_nil]
    vrund
    exact ⟨fun _ _ _ _ => ⟨by simp [acc, qword, dsumS], by simp [acc, qword, dsumS]⟩, YOnly.refl _ s⟩
  | n + 1, hn => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      WP.block_append_iff]
    refine WP.mono (macs_ok hr hr' ha hb n (by omega_using [hn])) fun s1 ⟨A1, o1⟩ => ?_
    rw [dotLoads, show ∀ (x y : Instr) (l : List Instr), [x, y] ++ l = [x] ++ ([y] ++ l) from fun _ _ _ => rfl,
      WP.block_append_iff]
    refine WP.mono (yld_ok (by rw [o1.rd, o1.wr, o1.gpr]; exact hr n (by omega_using [hn]))) fun s2 ⟨L2, o2⟩ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (yld_ok (by rw [o2.rd, o2.wr, o2.gpr, o1.rd, o1.wr, o1.gpr]; exact hr' n (by omega_using [hn])))
      fun s3 ⟨L3, o3⟩ => ?_
    refine WP.mono (ylanes (lane_dotOp n) (P := fun l t =>
        t.xmm .xmm5 = macES (acc n ((s3.proj l).xmm .xmm5)) ((s3.proj l).xmm .xmm0) ((s3.proj l).xmm .xmm1) ∧
        t.xmm .xmm6 = macOS (acc n ((s3.proj l).xmm .xmm6)) ((s3.proj l).xmm .xmm0) ((s3.proj l).xmm .xmm1))
      fun l _ => WP.mono (dotOpS_ok _ n) fun t ⟨h5, h6, ht⟩ => ⟨⟨h5, h6⟩, ht⟩) fun s4 ⟨M4, o4⟩ => ⟨?_, ?_⟩
    · intro l hl k hk
      obtain x0 : (s3.proj l).xmm .xmm0 = s.mem.readW (s.gpr .r10 + BitVec.ofNat 64 (1024 * n) +
          BitVec.ofNat 64 (16 * l)) 128 := by
        rw [State.proj_xmm, o3.lane _ (by decide) l hl, L2 l hl, o1.mem, o1.gpr]
      obtain x1 : (s3.proj l).xmm .xmm1 = s.mem.readW (s.gpr .rdx + BitVec.ofNat 64 (1024 * n) +
          BitVec.ofNat 64 (16 * l)) 128 := by
        rw [State.proj_xmm, L3 l hl, o2.mem, o2.gpr, o1.mem, o1.gpr]
      obtain x5 : (s3.proj l).xmm .xmm5 = s1.lane .xmm5 l := by
        rw [State.proj_xmm, o3.lane _ (by decide) l hl, o2.lane _ (by decide) l hl]
      obtain x6 : (s3.proj l).xmm .xmm6 = s1.lane .xmm6 l := by
        rw [State.proj_xmm, o3.lane _ (by decide) l hl, o2.lane _ (by decide) l hl]
      obtain e5 : s4.lane .xmm5 l = _ := (M4 l hl).1
      obtain e6 : s4.lane .xmm6 l = _ := (M4 l hl).2
      obtain a0 := ha n (by omega_using [hn]) l hl (2 * k) (by omega_using [hk])
      obtain a1 := ha n (by omega_using [hn]) l hl (2 * k + 1) (by omega_using [hk])
      obtain b0 := hb n (by omega_using [hn]) l hl (2 * k) (by omega_using [hk])
      obtain b1 := hb n (by omega_using [hn]) l hl (2 * k + 1) (by omega_using [hk])
      rw [← x0] at a0 a1
      rw [← x1] at b0 b1
      rw [show 4 * l + (2 * k + 1) = 4 * l + 2 * k + 1 by omega_using []] at a1 b1
      refine ⟨?_, ?_⟩
      · rw [e5, acc_succ, qword_macES hk (by rw [x5]; exact (A1 l hl k hk).1), a0, b0]
        rfl
      · rw [e6, acc_succ, qword_macOS hk (by rw [x6]; exact (A1 l hl k hk).2), a1, b1]
        rfl
    · exact (((o1.trans o2).trans o3).trans o4).mono (by simp)

/-- After `i` iterations of the loop, from `s₀`. -/
structure DI (o a b : Addr) (c : Nat) (s₀ : State) (i : Nat) (s : State) : Prop where
  r8 : s.gpr .r8 = coeffAddr o (8 * i)
  r10 : s.gpr .r10 = coeffAddr a (8 * i)
  rdx : s.gpr .rdx = coeffAddr b (8 * i)
  keep : Keep [.r8, .r10, .rdx, .rcx, .rax] s₀ s
  yc : YConsts s
  frame : Frame [pR o] s₀.mem s.mem
  done : ∀ k < 8 * i, IsOut (coeffAt s.mem o k) (dotOut s₀.mem a b c k)

section
variable {o a b : Addr} {c : Nat} {s₀ : State} (hc0 : 0 < c) (hc8 : c ≤ 8) (hwo : pR o ∈ s₀.wr)
  (hra : ∀ j < c, ∀ k, k + 8 ≤ 256 → InRegions (s₀.rd ++ s₀.wr) (coeffAddr (a + BitVec.ofNat 64 (1024 * j)) k) 32)
  (hrb : ∀ j < c, ∀ k, k + 8 ≤ 256 → InRegions (s₀.rd ++ s₀.wr) (coeffAddr (b + BitVec.ofNat 64 (1024 * j)) k) 32)
  (hda : ∀ j < c, (pR (a + BitVec.ofNat 64 (1024 * j))).Disjoint (pR o))
  (hdb : ∀ j < c, (pR (b + BitVec.ofNat 64 (1024 * j))).Disjoint (pR o))
  (hA : ∀ j < c, ∀ k < 256, (famS s₀.mem a j k).natAbs < rowB j) (hB : ∀ j < c, ∀ k < 256, (famS s₀.mem b j k).natAbs < 92184587)
include hc0 hc8 hwo hra hrb hda hdb hA hB

theorem step {i : Nat} (hi : i < 32) {s : State} (hI : DI o a b c s₀ i s) :
    WP isa (.block (dotBody c ++ ([.alu .sub .rcx (.imm 1)] : List Instr))) s fun s' =>
      DI o a b c s₀ (i + 1) s' ∧ s'.gpr .rcx = s.gpr .rcx - 1 ∧ s'.zf = some (s.gpr .rcx - 1 == 0) := by
  obtain j0 : 8 * i + 8 ≤ 256 := by omega_using [hi]
  -- the values of the coefficients loaded
  obtain hv : ∀ (p : Addr), (∀ j < c, (pR (p + BitVec.ofNat 64 (1024 * j))).Disjoint (pR o)) → ∀ j < c, ∀ l < 2,
      ∀ e < 4, (dword (s.mem.readW (coeffAddr p (8 * i) + BitVec.ofNat 64 (1024 * j) + BitVec.ofNat 64 (16 * l)) 128)
        e).toInt = famS s₀.mem p j (8 * i + (4 * l + e)) := fun p hd j hj l hl e he => by
    rw [addr_fam, dword_readW _ _ he, lane_load, coeffAddr_add, ← coeffAt_eq, famS, ← Nat.add_assoc,
      coeffAt_frame hI.frame (fun r hr => by rw [List.mem_singleton.mp hr]; exact hd j hj) (by rw [n_eq]; omega_using [hi, hl, he])]
  simp only [dotBody, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (macs_ok (Av := fun j t => famS s₀.mem a j (8 * i + t)) (Bv := fun j t => famS s₀.mem b j (8 * i + t))
    (fun j hj => by
      rw [hI.r10, hI.keep.2.1, hI.keep.2.2, addr_fam]; exact hra j hj _ j0)
    (fun j hj => by
      rw [hI.rdx, hI.keep.2.1, hI.keep.2.2, addr_fam]; exact hrb j hj _ j0)
    (fun j hj l hl e he => by rw [hI.r10]; exact hv a hda j hj l hl e he)
    (fun j hj l hl e he => by rw [hI.rdx]; exact hv b hdb j hj l hl e he)
    c (Nat.le_refl _)) fun s2 ⟨A2, o12⟩ => ?_
  simp only [AccOk, acc_pos hc0] at A2
  rw [WP.block_append_iff]
  refine WP.mono (ylanes lane_dotRed (P := fun l t => t.xmm .xmm5 = redVS ((s2.proj l).xmm .xmm5) ((s2.proj l).xmm .xmm6))
    fun l hl => WP.mono (dotRedS_ok (yonly_yconsts o12 hI.yc (by decide) (by decide) l hl)) fun t ⟨h5, ht⟩ => ⟨h5, ht⟩)
    fun s3 ⟨R3, o3⟩ => ?_
  obtain o13 := o12.trans o3
  -- the eight results
  obtain hres : ∀ l < 2, ∀ e < 4, IsOut (dword (s3.lane .xmm5 l) e) (dotOut s₀.mem a b c (8 * i + 4 * l + e)) := by
    intro l hl e he
    obtain e3 : s3.lane .xmm5 l = _ := R3 l hl
    obtain ⟨d1, d2⟩ := dot_laneS (e := (s2.proj l).xmm .xmm5) (o := (s2.proj l).xmm .xmm6)
      (A := fun j t => famS s₀.mem a j (8 * i + (4 * l + t)))
      (B := fun j t => famS s₀.mem b j (8 * i + (4 * l + t))) hc8
      (fun j hj t ht => hA j hj _ (by omega_using [hi, hl, ht])) (fun j hj t ht => hB j hj _ (by omega_using [hi, hl, ht]))
      (fun k hk => by rw [State.proj_xmm]; exact (A2 l hl k hk).1)
      (fun k hk => by rw [State.proj_xmm, (A2 l hl k hk).2]; simp only [Nat.add_assoc]) he
    rw [e3]
    refine ⟨d1, d2.trans ?_⟩
    simp only [dotOut, Nat.add_assoc]
  obtain g3 : s3.gpr .r8 = coeffAddr o (8 * i) := by rw [o13.gpr, hI.r8]
  obtain w0 : InRegions s3.wr (s3.gpr .r8) 32 := by
    rw [o13.wr, g3, hI.keep.2.2]; exact f_in32 hwo j0
  vrund [State.store256_eq, State.setMem_gpr, State.setMem_wr, State.setMem_mem, State.setMem_rd,
    State.setMem_ymm, w0, sx32]
  rw [g3, o13.mem]
  obtain p8 : coeffAddr o (8 * i) + 32 = coeffAddr o (8 * (i + 1)) := by
    rw [show (32 : BitVec 64) = BitVec.ofNat 64 (4 * 8) from rfl, coeffAddr_add, show 8 * i + 8 = 8 * (i + 1) by omega_using []]
  obtain pa : ∀ p : Addr, coeffAddr p (8 * i) + 32 = coeffAddr p (8 * (i + 1)) := fun p => by
    rw [show (32 : BitVec 64) = BitVec.ofNat 64 (4 * 8) from rfl, coeffAddr_add, show 8 * i + 8 = 8 * (i + 1) by omega_using []]
  refine ⟨⟨?_, ?_, ?_, ⟨fun r hr => ?_, ?_, ?_⟩, ?_, ?_, fun k hk => ?_⟩, by rw [o13.gpr], by rw [o13.gpr]⟩
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq, State.setMem_gpr]
    exact p8
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq, State.setMem_gpr]
    rw [o13.gpr, hI.r10]; exact pa a
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq, State.setMem_gpr]
    rw [o13.gpr, hI.rdx]; exact pa b
  · have hr0 := hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, ite_false,
      State.setMem_gpr]
    rw [o13.gpr, hI.keep.1 r hr0]
  · simp only [RegUpd.rd_setReg, RegUpd.rd_setFlags, State.setMem_rd]; rw [o13.rd, hI.keep.2.1]
  · simp only [RegUpd.wr_setReg, RegUpd.wr_setFlags, State.setMem_wr]; rw [o13.wr, hI.keep.2.2]
  · exact ylanes_gpr (s := s3) (fun r l => by simp only [lane_setReg, lane_setFlags, State.setMem_lane]) o13 hI.yc
      (by decide) (by decide)
  · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags, State.setMem_mem]
    exact hI.frame.writeW (List.mem_singleton_self _) _ (pR_contains32 _ j0)
  · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags, State.setMem_mem]
    rw [coeffAt_write256 _ _ j0 _ (by omega_using [hi, hk])]
    split
    · rw [State.ymm, extract_ymm _ _ (by omega_using [hk])]
      split
      · have := hres 0 (by decide) (k - 8 * i) (by omega_arith)
        rw [show 8 * i + 4 * 0 + (k - 8 * i) = k by omega_arith] at this; exact this
      · have := hres 1 (by decide) (k - 8 * i - 4) (by omega_using [hk])
        rw [show 8 * i + 4 * 1 + (k - 8 * i - 4) = k by omega_arith] at this; exact this
    · exact hI.done k (by omega_arith)

/-- The loop, from the constants and the pointers, in `s₀`. -/
theorem pass_ok (h8 : s₀.gpr .r8 = o) (h10 : s₀.gpr .r10 = a) (hdx : s₀.gpr .rdx = b) (hc : YConsts s₀) :
    WP isa (rcxLoop 32 (dotBody c)) s₀ fun s' => (∀ k < 256, IsOut (coeffAt s'.mem o k) (dotOut s₀.mem a b c k)) ∧
      Keep [.r8, .r10, .rdx, .rcx, .rax] s₀ s' ∧ Frame [pR o] s₀.mem s'.mem := by
  refine WP.mono (wp_rcxLoopY (N := 32) (by decide) (by decide) (DI o a b c s₀)
    (fun u og hy _ => ⟨by rw [og.keep.gpr (by decide), h8, Nat.mul_zero, coeffAddr, Nat.mul_zero, add_ofNat_zero],
      by rw [og.keep.gpr (by decide), h10, Nat.mul_zero, coeffAddr, Nat.mul_zero, add_ofNat_zero],
      by rw [og.keep.gpr (by decide), hdx, Nat.mul_zero, coeffAddr, Nat.mul_zero, add_ofNat_zero],
      og.keep.mono (by simp), ylanes_gpr (s := s₀) (og.lane hy) (YOnly.refl [] s₀) hc (by decide) (by decide),
      by rw [og.mem]; exact Frame.refl _ _, fun k hk => absurd hk (by omega_using [])⟩)
    (fun i hi u hI => step hc0 hc8 hwo hra hrb hda hdb hA hB hi hI)) fun u hI => ⟨fun k hk => hI.done k (by omega_using [hk]), hI.keep, hI.frame⟩

end

/-! ## The function -/

theorem sum_correct {c : Nat} (hc0 : 0 < c) (hc8 : c ≤ 8)
    (hk : Code.allInstrs (writesIn [.rax, .rcx, .rdx, .r8, .r10]) (dotAvx2 c) = true)
    (hctl : ctlOk (dotAvx2 c) = true) (s : State) (hs : (sumK true c).pre s) :
    ∃ t s', Exec isa (dotAvx2 c) s t s' ∧ abiPreserved s s' ∧ (sumK true c).post s s' := by
  obtain ⟨hrd, hwr, d1, d2, r1, pa, pb⟩ := hs
  have hW : WP isa (dotAvx2 c) s fun s' => (Representation.sum true).Is s'.mem (s.gpr .rdi) (Representation.encode true (Proof.MlDsa.dotNTT
      (fun j => (Representation.row true j).val s.mem (s.gpr .rsi + BitVec.ofNat 64 (1024 * j)))
      (fun j => (Representation.hat true).val s.mem (s.gpr .rdx + BitVec.ofNat 64 (1024 * j))) c)) ∧
      Frame [pR (s.gpr .rdi)] s.mem s'.mem := by
    refine WP.seq ?_
    rw [WP.block_append_iff]
    refine WP.mono (yconsts_ok s) fun s2 ⟨c2, k2, m2, _, _⟩ => ?_
    refine WP.mono (Q := fun (s3 : State) => s3.gpr .r8 = s.gpr .rdi ∧ s3.gpr .r10 = s.gpr .rsi ∧
        GOnly [.r8, .r10] s2 s3 ∧ s3.ymmHi = s2.ymmHi)
      (by vrund [k2.gpr (r := .rdi) (by decide), k2.gpr (r := .rsi) (by decide)]; exact ⟨by gonlyd, rfl⟩)
      fun s3 ⟨h8, h10, og, hy⟩ => ?_
    have c3 : YConsts s3 := ylanes_gpr (s := s2) (GOnly.lane og hy) (YOnly.refl [] s2) c2 (by decide) (by decide)
    have k3 : Keep [.rax, .r8, .r10] s s3 := (k2.trans og.keep).mono (by simp)
    have m3 : s3.mem = s.mem := by rw [og.mem, m2]
    have hr : ∀ p : Addr, famR p c ∈ s.rd → ∀ j < c, ∀ k, k + 8 ≤ 256 →
        InRegions (s3.rd ++ s3.wr) (coeffAddr (p + BitVec.ofNat 64 (1024 * j)) k) 32 := fun p hp j hj k hk =>
      ⟨famR p c, by rw [k3.2.1]; exact List.mem_append_left _ hp, by
        rw [coeffAddr, VG.Offset.add_add]; exact VG.Offset.contains_base _ (by omega_using [hj, hk]) (by omega_using [hc8, hj, hk])⟩
    refine WP.seq (WP.mono (pass_ok (s₀ := s3) hc0 hc8 (by rw [k3.2.2, hwr]; exact List.mem_singleton_self _)
      (hr _ (by rw [hrd]; simp)) (hr _ (by rw [hrd]; simp))
      (fun j hj => (d1.sub_right (fam_sub _ hj)).symm) (fun j hj => (d2.sub_right (fam_sub _ hj)).symm)
      (fun j hj k hk => by rw [m3]; exact rowB_of (pa j hj) hk)
      (fun j hj k hk => by rw [m3]; exact hatB_of (pb j hj) hk)
      h8 h10 (k3.gpr (by decide)) c3) fun u ⟨hP, _, fu⟩ => ?_)
    refine WP.mono (Q := fun (v : State) => v.mem = u.mem) (by simp only [yepi]; vrund; rfl) fun v hv => ?_
    rw [hv]
    exact ⟨dotOut_is m3 hP, by rw [← m3]; exact fu⟩
  obtain ⟨tr, s', he, ⟨hP, hf⟩, hk2⟩ := WP.keep [.rax, .rcx, .rdx, .r8, .r10] hW (writesOnly_of hk)
  exact ⟨tr, s', he, abiPreserved_of_ctl hctl he (gprPreserved_of hk2 (by decide) hf (by simpa using r1)), hP⟩

theorem sum_verified4 : Verified X86_64.target (dotAvx2 4) (Representation.dotContract 4 true X86_64.abi) :=
  Verified.of_correct (sum_correct (by decide) (by decide) (by decide +kernel) (by decide +kernel))
    (VG.Taint.constantTime (A := taint) sumτ (sum_agree true 4) (by taint_decide)) (by sum_implies 4)

theorem sum_verified5 : Verified X86_64.target (dotAvx2 5) (Representation.dotContract 5 true X86_64.abi) :=
  Verified.of_correct (sum_correct (by decide) (by decide) (by decide +kernel) (by decide +kernel))
    (VG.Taint.constantTime (A := taint) sumτ (sum_agree true 5) (by taint_decide)) (by sum_implies 5)

theorem sum_verified6 : Verified X86_64.target (dotAvx2 6) (Representation.dotContract 6 true X86_64.abi) :=
  Verified.of_correct (sum_correct (by decide) (by decide) (by decide +kernel) (by decide +kernel))
    (VG.Taint.constantTime (A := taint) sumτ (sum_agree true 6) (by taint_decide)) (by sum_implies 6)

theorem sum_verified7 : Verified X86_64.target (dotAvx2 7) (Representation.dotContract 7 true X86_64.abi) :=
  Verified.of_correct (sum_correct (by decide) (by decide) (by decide +kernel) (by decide +kernel))
    (VG.Taint.constantTime (A := taint) sumτ (sum_agree true 7) (by taint_decide)) (by sum_implies 7)

theorem sum_verified8 : Verified X86_64.target (dotAvx2 8) (Representation.dotContract 8 true X86_64.abi) :=
  Verified.of_correct (sum_correct (by decide) (by decide) (by decide +kernel) (by decide +kernel))
    (VG.Taint.constantTime (A := taint) sumτ (sum_agree true 8) (by taint_decide)) (by sum_implies 8)

end VG.Proof.MlDsa.X86_64.Arith.YDot
