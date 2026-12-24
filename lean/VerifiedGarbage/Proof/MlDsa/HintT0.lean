module

public import VerifiedGarbage.Proof.MlDsa.SmallContract
public import VerifiedGarbage.Proof.MlDsa.SmallBits
public import VerifiedGarbage.Proof.MlDsa.Sparse
public import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MlDsa.Arith.Mem
import VerifiedGarbage.Proof.MlDsa.Arith.Negacyclic
import VerifiedGarbage.Proof.MlDsa.KeyGen.Poly
import VerifiedGarbage.Proof.MlDsa.Pack.Bits
import VerifiedGarbage.Proof.MlDsa.Round.Decompose
import VerifiedGarbage.Proof.MlDsa.Round.Ones
import VerifiedGarbage.Proof.MlDsa.Verify.Norm
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Mont.Read

/-!
# ML-DSA: the hints from sums of windows of the packed `t₀`

The contract of `vg_mldsa_hint_t0`, which computes `c · t₀` as a sum of windows
of halfwords (`tV`) and from it the hints of `w - c s₂ + c t₀`, stated about numbers
(`prodAt`, `hintAt`), and what these are in the specification (`prodAt_zq`,
`hintAt_eq`, `prodsOk_iff`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.HintT0

open VG VG.Spec.MlDsa
open VG.Proof.MlDsa VG.Proof.MlDsa.Arith VG.Proof.MlDsa.Round
open VG.Proof.MlDsa.SmallBits (num num_succ num_read num_lt)
open VG.Spec.Sha3 (bytesAt)

/-! ## The values -/

/-- Field `i` of the packed polynomial at `p`: `4096` less its coefficient. -/
def fld (m : Mem) (p : Addr) (i : Nat) : Nat := num m p 416 / 2 ^ (13 * i) % 2 ^ 13

theorem fld_lt (m : Mem) (p : Addr) (i : Nat) : fld m p i < 8192 := Nat.mod_lt _ (by decide)

/-- Entry `j` of the table of windows. -/
def tV (m : Mem) (p : Addr) (j : Nat) : Nat := if j / 256 = 1 then 8192 - fld m p (j % 256) else fld m p (j % 256)

theorem tV_le (m : Mem) (p : Addr) (j : Nat) : tV m p j ≤ 8192 := by
  have := fld_lt m p (j % 256)
  unfold tV
  split <;> omega_using [this]

/-- Coefficient `j` of `c t₀`, from the packed `t₀` at `p` and the `τ` offsets at `w`. -/
def prodAt (m : Mem) (p w : Addr) (τ j : Nat) : Int :=
  (sumNat (fun k => tV m p ((coeffAt m w k).toNat + j)) τ : Int) - 4096 * τ

/-- The number in `(-q/2, q/2]` of a residue in `[0, q)`. -/
def signed (x : Nat) : Int := if x ≤ 4190208 then x else (x : Int) - 8380417

/-- Whether adding the product changes the high bits: `t` is the sum of the low bits and the product, and `z`
whether the high bits are 0. -/
abbrev changes (γ : Nat) (t : Int) (z : Prop) : Prop := (γ : Int) < t ∨ t < -(γ : Int) ∨ (t = -(γ : Int) ∧ ¬ z)

/-- Hint `j`, from the low bits at `l` of the polynomial at `u`. -/
def hintAt (m : Mem) (p w l u : Addr) (τ γ j : Nat) : Nat :=
  if changes γ (signed (coeffAt m l j).toNat + prodAt m p w τ j) (coeffAt m l j = coeffAt m u j) then 1 else 0

/-- The products at the first `n` coefficients are in `(-γ, γ)`. -/
def prodsOk (m : Mem) (p w : Addr) (τ γ n : Nat) : Prop := ∀ j < n, -(γ : Int) < prodAt m p w τ j ∧ prodAt m p w τ j < γ

instance (m : Mem) (p w : Addr) (τ γ n : Nat) : Decidable (prodsOk m p w τ γ n) :=
  inferInstanceAs (Decidable (∀ j < n, -(γ : Int) < prodAt m p w τ j ∧ prodAt m p w τ j < γ))

theorem sum_le (m : Mem) (p w : Addr) (j : Nat) : ∀ n, sumNat (fun k => tV m p ((coeffAt m w k).toNat + j)) n ≤ n * 8192 :=
  fun _ => sumNat_le fun _ _ => tV_le m p _

theorem prodAt_bounds (m : Mem) (p w : Addr) (τ j : Nat) : -(4096 * τ : Int) ≤ prodAt m p w τ j ∧ prodAt m p w τ j ≤ 4096 * τ := by
  have := sum_le m p w j τ
  unfold prodAt
  omega_using [this]

/-! ## The contract -/

/-- What the values must be. -/
structure HintPre (m : Mem) (w l u : Addr) (τ γ : Nat) : Prop where
  tau0 : 0 < τ
  tau61 : τ ≤ 61
  gam1 : 1 ≤ γ
  gam2 : γ ≤ 524288
  off : ∀ k < τ, (coeffAt m w k).toNat ≤ 512
  low : ∀ j < 256, (coeffAt m l j).toNat < q ∧ -524288 ≤ signed (coeffAt m l j).toNat ∧ signed (coeffAt m l j).toNat ≤ 524288
  red : Reduced m u

/-- The memory `vg_mldsa_hint_t0` works in, after the offsets at `w`. -/
abbrev wsR (w : Addr) : Region := ⟨w + BitVec.ofNat 64 1376, 1856⟩

/-- `vg_mldsa_hint_t0(v: *const [u8; 416], w: *mut [u8; 3232], tau: u64, gamma2: u64, low: *mut [u32; 256], u: *const [u32; 256]) -> u64`. -/
def hintSig : Sig where
  params := [("v", .array false .u8 416), ("w", .array true .u8 3232), ("tau", .int .u64 true),
    ("gamma2", .int .u64 true), ("low", .array true .u32 256), ("u", .array false .u32 256)]
  ret := some .u64

/-- Writes over the low bits at `low` of the polynomial at `u` the hints of adding `c t₀` to it, where the packed `t₀` is at `v` and
the offsets of the `tau` windows of `c` at `w`, and returns their number, plus `2³²` if `c t₀` is in `(-gamma2, gamma2)`. It
works in the last 1,856 bytes at `w` and changes no others there. May leak the offsets. -/
def hintContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  hintSig.contract A
    (pre := fun _v w tau gamma2 low u m => HintPre m w low u tau.toNat gamma2.toNat)
    (post := fun v w tau gamma2 low u m m' r =>
      (∀ j < 256, coeffAt m' low j = BitVec.ofNat 32 (hintAt m v w low u tau.toNat gamma2.toNat j)) ∧
      r = BitVec.ofNat 64 (sumNat (hintAt m v w low u tau.toNat gamma2.toNat) 256 + if prodsOk m v w tau.toNat gamma2.toNat 256 then 4294967296 else 0) ∧
      Frame [wsR w, ⟨low, 1024⟩] m m')
    (writeArgs := true)
    (stack := stack)
    (leak := some fun _v w tau _gamma2 _low _u m => leakBytes (bytesAt m w (4 * tau.toNat)))

/-! ## The table from the packed polynomial -/

theorem num_add (m : Mem) : ∀ (i j : Nat) (a : Addr), num m a (i + j) = num m a i + 2 ^ (8 * i) * num m (a + BitVec.ofNat 64 i) j
  | 0, j, a => by
    rw [Nat.zero_add, show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a, Nat.mul_zero, Nat.pow_zero, Nat.one_mul]
    exact (Nat.zero_add _).symm
  | i + 1, j, a => by
    rw [Nat.add_right_comm, num_succ, num_succ, num_add m i j, BitVec.add_assoc, show (1 : Addr) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, Nat.add_comm 1 i,
      show 8 * (i + 1) = 8 + 8 * i by omega_using [], Nat.pow_add, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

/-- The fields of group `g`, of 13 bytes. -/
theorem fld_group (m : Mem) (p : Addr) {g e : Nat} (hg : g < 32) (he : e < 8) :
    fld m p (8 * g + e) = num m (p + BitVec.ofNat 64 (13 * g)) 13 / 2 ^ (13 * e) % 2 ^ 13 := by
  rw [fld, ← Pack.digits_group (d := 13) (c := 8) (nb := 13) rfl (fun a ha => by
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha; exact b.isLt) he, ← List.map_drop, ← List.map_take, MlKem.bytesAt_slice m p (by omega_using [hg])]

/-- Four fields from each of the two quadwords the code loads of a group. -/
theorem fld_read (m : Mem) (p : Addr) {g e : Nat} (hg : g < 32) (he : e < 4) :
    fld m p (8 * g + e) = (m.readW (p + BitVec.ofNat 64 (13 * g)) 64).toNat / 2 ^ (13 * e) % 2 ^ 13 ∧
    fld m p (8 * g + (4 + e)) = (m.readW (p + BitVec.ofNat 64 (13 * g + 5)) 64 >>> 12).toNat / 2 ^ (13 * e) % 2 ^ 13 := by
  have rd : ∀ a, (m.readW a 64).toNat = num m a 8 := fun a => by
    rw [num_read, Mem.readW, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (BitVec.isLt _)
  rw [fld_group m p hg (by omega_using [he]), fld_group m p hg (by omega_using [he]), BitVec.toNat_ushiftRight, rd, rd, BitVec.ofNat_add, ← BitVec.add_assoc]
  generalize p + BitVec.ofNat 64 (13 * g) = a
  have h1 : num m a 13 = num m a 8 + 2 ^ 64 * num m (a + BitVec.ofNat 64 8) 5 := num_add m 8 5 a
  have h2 : num m a 13 = num m a 5 + 2 ^ 40 * num m (a + BitVec.ofNat 64 5) 8 := num_add m 5 8 a
  have h3 := num_lt m a 5
  constructor
  · rw [h1]
    rcases (by omega_using [he] : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3) with rfl | rfl | rfl | rfl <;> omega_using []
  · rw [h2, Nat.shiftRight_eq_div_pow]
    rcases (by omega_using [he] : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3) with rfl | rfl | rfl | rfl <;> omega_using [h3]

/-! ## The specification's values -/

theorem hint_cancel (r c : Zq) : r + c + (-c) = r := by
  apply Fin.ext
  rw [Arith.val_add', Arith.val_add', Arith.val_neg]
  have hr := r.isLt
  have hc := c.isLt
  simp only [q] at *
  omega_using []

private theorem hbF_mod {γ a : Nat} (hγ : γ ∈ gamma2s) (ha : a < q) : hbF γ a % hbM γ = if hbF γ a = hbM γ then 0 else hbF γ a := by
  split
  · rename_i h; rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_ne (hbF_le hγ ha) ‹_›)

/-- By cases on whether `r` and `r + c` are at the top of their range and the carry of `r + c` past `q`. -/
theorem high_changes {γ : Nat} (hγ : γ ∈ gamma2s) (r : Zq) (c : Int) (hc : -4000000 ≤ c ∧ c ≤ 4000000) :
    highBits γ (r + ofInt c) ≠ highBits γ r ↔ changes γ (lowBits γ r + c) (highBits γ r = 0) := by
  rw [highBits_eq hγ, highBits_eq hγ, lowBits_eq hγ, Round.val_add, hbF_mod hγ r.isLt, hbF_mod hγ (Nat.mod_lt _ (by decide))]
  have hv := KeyGen.ofInt_val c
  have hr := r.isLt
  have hx := (ofInt c).isLt
  generalize r.val = a at *
  generalize (ofInt c).val = x at *
  unfold changes
  by_cases hf : hbF γ a = hbM γ <;> simp only [hf, ite_true, ite_false] <;>
  by_cases hn : hbF γ ((a + x) % q) = hbM γ <;> simp only [hn, ite_true, ite_false] <;>
  rcases mem_gamma2s hγ with rfl | rfl <;>
    simp only [hbF, hbM, q, Nat.reduceMul, Nat.reduceSub, Nat.reduceDiv] at * <;>
    simp (disch := decide) only [Nat.add_sub_assoc, Nat.reduceSub] at * <;>
    rcases Nat.lt_or_ge (a + x) 8380417 with hs | hs <;>
    (first | rw [Nat.mod_eq_of_lt hs] at * | rw [Nat.mod_eq_sub_mod hs, Nat.mod_eq_of_lt (by omega_using [hr, hv])] at *) <;>
    first | omega | (rcases Int.lt_or_le c 0 with hc0 | hc0 <;> omega_arith)

theorem makeHint_changes {γ : Nat} (hγ : γ ∈ gamma2s) (r : Zq) (c : Int) (hc : -4000000 ≤ c ∧ c ≤ 4000000) :
    makeHint γ (-ofInt c) (r + ofInt c) = decide (changes γ (lowBits γ r + c) (highBits γ r = 0)) := by
  unfold makeHint
  rw [hint_cancel]
  simp only [high_changes hγ r c hc]

/-- The low bits, from their residue modulo `q`, and when the high bits are 0. -/
theorem signed_low {γ : Nat} (hγ : γ ∈ gamma2s) (r : Zq) : signed (ofInt (lowBits γ r)).val = lowBits γ r ∧
    (highBits γ r = 0 ↔ (ofInt (lowBits γ r)).val = r.val) ∧ -(γ : Int) ≤ lowBits γ r ∧ lowBits γ r ≤ γ := by
  have hr := r.isLt
  rw [lowBits_val hγ, highBits_eq hγ, lowBits_eq hγ, hbF_mod hγ hr]
  generalize r.val = a at *
  unfold signed
  have hq : q = 8380417 := rfl
  have key : ∀ M g : Nat, (g = 95232 ∧ M = 44 ∨ g = 261888 ∧ M = 16) → ∀ f, f = (a + g - 1) / (2 * g) →
      ∀ k z, (f = M ∧ k = 0 ∧ z = q ∨ f ≠ M ∧ k = f ∧ z = 0) → ∀ x, x = (if a < k * (2 * g) then a + q - k * (2 * g) else a - k * (2 * g)) →
      (if x ≤ 4190208 then (x : Int) else x - 8380417) = (a : Int) - ((k * (2 * g) : Nat) : Int) - z ∧ (((k : Nat) : Int) = 0 ↔ x = a) ∧
        -(g : Int) ≤ (a : Int) - ((k * (2 * g) : Nat) : Int) - z ∧ (a : Int) - ((k * (2 * g) : Nat) : Int) - z ≤ g := by
    rintro M g (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) f hf k z hk x hx
    all_goals
      rw [hq] at *
      clear hγ
      rcases hk with ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ <;> split at hx <;> split <;> omega_arith
  have := key (hbM γ) γ (by rcases mem_gamma2s hγ with rfl | rfl <;> decide) (hbF γ a) rfl (if hbF γ a = hbM γ then 0 else hbF γ a)
    (if hbF γ a = hbM γ then q else 0) (by split <;> simp [*]) _ rfl
  by_cases hf : hbF γ a = hbM γ <;> simp only [hf, ite_true, ite_false] at this ⊢ <;> exact this

/-- The table's windows are of the polynomial packed at `p`. -/
theorem tV_win {m : Mem} {p : Addr} : WinFn (tV m p) 4096 ((toRq (bitUnpack (bytesAt m p 416) 4095 4096))[·]!) := fun i hi => by
  have hk : i % 256 < 256 := Nat.mod_lt i (by decide)
  have hf := fld_lt m p (i % 256)
  have hv : (bitUnpack (bytesAt m p 416) 4095 4096)[i % 256]! = (4096 : Int) - fld m p (i % 256) := by
    rw [getElem!_pos (bitUnpack _ 4095 4096) _ hk, Pack.bitUnpack_get _ _ _ hk]
    rfl
  simp only [toRq_get _ hk, hv]
  unfold tV
  by_cases h : i / 256 = 1
  · rw [ite_eq_left h, ite_eq_right (by omega_using [h])]
    exact ofNat_int (by omega_using [hf])
  · rw [ite_eq_right h, ite_eq_left (by omega_using [h, hi]), ← ofInt_neg]
    exact ofNat_int (by omega_using [hf])

/-- `c t₀`, for the polynomial packed at `p`. -/
abbrev ct0 (m : Mem) (p : Addr) (c : IPoly) : Poly :=
  nttInv (multiplyNTT (ntt (toRq c)) (ntt (toRq (bitUnpack (bytesAt m p 416) 4095 4096))))

/-- The sums of windows are `c t₀`. -/
theorem prodAt_zq {m : Mem} {p w : Addr} {τ : Nat} {c : IPoly} (hc : Chal τ c) (hw : WinAt m w c) {j : Nat} (hj : j < 256) :
    ofInt (prodAt m p w τ j) = (ct0 m p c)[j]! := by
  have h := winFn_get hc hw (tV_win (m := m) (p := p)) hj
  rw [ct0, inv_mul _ _ hj]
  have e := ofNat_int (N := sumNat (fun k => tV m p ((coeffAt m w k).toNat + j)) τ) (b := 4096 * τ) (v := prodAt m p w τ j)
    (by unfold prodAt; omega_using [])
  rw [e] at h
  grind

/-- What `vg_mldsa_hint_t0` writes for `f`, `w - c s₂`, at `u`, with its low bits at `l`. -/
theorem hintAt_eq {m : Mem} {p w l u : Addr} {τ γ : Nat} {c : IPoly} {f : Poly} (hγ : γ ∈ gamma2s) (hτ : τ ≤ 61) (hc : Chal τ c)
    (hw : WinAt m w c) (hl : PolyIs m l (f.map fun r => ofInt (lowBits γ r))) (hu : PolyIs m u f) {j : Nat} (hj : j < 256) :
    hintAt m p w l u τ γ j = (Vector.zipWith (fun ci fi => makeHint γ (-ci) (fi + ci)) (ct0 m p c) f)[j]!.toNat := by
  have hb := prodAt_bounds m p w τ j
  obtain ⟨s1, s2, _⟩ := signed_low hγ f[j]!
  have h1 : (coeffAt m l j).toNat = (ofInt (lowBits γ f[j]!)).val := by
    rw [← Arith.polyAt_val hl.1 hj, hl.2, getElem!_pos _ j hj, Vector.getElem_map, ← getElem!_pos f j hj]
  have h2 : (coeffAt m u j).toNat = f[j]!.val := by rw [← Arith.polyAt_val hu.1 hj, hu.2]
  rw [getElem!_pos _ j hj, Vector.getElem_zipWith, ← getElem!_pos _ j hj, ← getElem!_pos f j hj, ← prodAt_zq hc hw hj,
    makeHint_changes hγ _ _ (by omega_using [hb, hτ])]
  unfold hintAt
  have hz : coeffAt m l j = coeffAt m u j ↔ highBits γ f[j]! = 0 := by rw [s2, ← h1, ← h2]; exact BitVec.toNat_inj.symm
  simp only [h1, s1, hz]
  by_cases hp : changes γ (lowBits γ f[j]! + prodAt m p w τ j) (highBits γ f[j]! = 0)
  · rw [ite_eq_left hp, decide_eq_true hp]; rfl
  · rw [ite_eq_right hp, decide_eq_false hp]; rfl

theorem sumNat_ones (f : Vector Bool n) {g : Nat → Nat} (h : ∀ j < 256, g j = f[j]!.toNat) : sumNat g 256 = hintOnes [f] := by
  rw [Round.hintOnes_onesTo]
  have : ∀ i ≤ 256, sumNat g i = Round.onesTo f i := fun i hi => by
    induction i with
    | zero => rfl
    | succ i ih => rw [sumNat, Round.onesTo_succ, ih (by omega_using [hi]), h i (by omega_using [hi])]
  exact this 256 (Nat.le_refl _)

private theorem norm_lt_iff (x : Int) (γ : Nat) (hx : -4190209 < x ∧ x < 4190209) (hγ : γ ≤ 524288) :
    normZq (ofInt x) < γ ↔ -(γ : Int) < x ∧ x < γ := by
  rw [Round.normZq_lt]
  have h := KeyGen.ofInt_val x
  have hl := (ofInt x).isLt
  generalize (ofInt x).val = a at *
  simp only [q] at *
  omega_arith

theorem prodsOk_iff {m : Mem} {p w : Addr} {τ γ : Nat} {c : IPoly} (hγ : 0 < γ ∧ γ ≤ 524288) (hτ : τ ≤ 61) (hc : Chal τ c)
    (hw : WinAt m w c) : prodsOk m p w τ γ 256 ↔ normRq [ct0 m p c] < γ := by
  rw [Round.normRq_lt]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  have hb := prodAt_bounds m p w τ j
  rw [← prodAt_zq hc hw hj, norm_lt_iff _ γ (by omega_using [hb, hτ]) hγ.2]

end VG.Proof.MlDsa.HintT0
