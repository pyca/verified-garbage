module

public import VerifiedGarbage.Impl.MlKem.PPC64LE.Codec
public import VerifiedGarbage.Proof.MlKem.Mem
public import VerifiedGarbage.Proof.Framework.PPC64LE.Vector
import VerifiedGarbage.Proof.Framework.PPC64LE.VWords
import VerifiedGarbage.Proof.MlKem.PPC64LE.NttVBfly
import VerifiedGarbage.Proof.Framework.Omega

/-!
# ML-KEM on PPC64LE: the bytes `lxvd2x` loads, and rows of coefficients

The functions that read sixteen bytes at a time and store a polynomial
thirty-two coefficients at a time (`vg_mlkem_cbd2`, `vg_mlkem_decode12`):
byte `j` of what `lxvd2x` loads is the register's byte `lxPos j`
(`vbyte_load`), and the coefficients after eight rows of four are stored
(`rows`, `coeffAt_rows`, `frame_rows`).
-/

-- separate module: vg_mlkem_decode12's proof (Decode12.lean) uses it too, in the change that vectorizes it

@[expose] public section

namespace VG.Proof.MlKem.PPC64LE.VRows

open VG VG.PPC64LE VG.Impl.MlKem.PPC64LE

theorem lxPos_lt : ∀ j < 16, lxPos j < 16 := by decide

/-- Byte `j` of sixteen bytes `lxvd2x` loads. -/
theorem vbyte_load (m : Mem) (a : Addr) {j : Nat} (hj : j < 16) :
    vbyte (swapDwords (m.read a 16)) (lxPos j) = m (a + BitVec.ofNat 64 j) := by
  have hp : (if lxPos j < 8 then lxPos j + 8 else lxPos j - 8) = 15 - j :=
    (by decide : ∀ j < 16, (if lxPos j < 8 then lxPos j + 8 else lxPos j - 8) = 15 - j) j hj
  rw [vbyte_swapDwords _ (lxPos_lt j hj), hp]
  apply BitVec.eq_of_getLsbD_eq
  intro r hr
  simp only [vbyte, BitVec.getLsbD_extractLsb', hr, decide_true, Bool.true_and]
  rw [getLsbD_read _ _ (by omega_using [hj, hr]), show (8 * (15 - (15 - j)) + r) / 8 = j by omega_using [hj, hr],
    show (8 * (15 - (15 - j)) + r) % 8 = r by omega_using [hj, hr]]

/-- The memory after the first `n` of the rows `f 0, f 1, …`, at `y`. -/
def rows (m : Mem) (y : Addr) (f : Nat → BitVec 128) : Nat → Mem
  | 0 => m
  | r + 1 => (rows m y f r).write (y + BitVec.ofNat 64 (16 * r)) 16 (swapDwords (f r))

theorem coeffAt_rows (m : Mem) (F : Addr) (f : Nat → BitVec 128) {i : Nat} (hi : i < 8) {j : Nat} (hj : j < 256) :
    ∀ n ≤ 8, coeffAt (rows m (coeffAddr F (32 * i)) f n) F j =
      if 32 * i ≤ j ∧ j < 32 * i + 4 * n then vword (f ((j - 32 * i) / 4)) (((j - 32 * i) % 4) ^^^ 1)
      else coeffAt m F j
  | 0, _ => by rw [ite_eq_right (by omega_using []), rows]
  | n + 1, hn => by
    rw [rows, show 16 * n = 4 * (4 * n) by omega_using [], VBfly.coeffAddr_add,
      VBfly.coeffAt_row _ _ _ _ hj (by omega_using [hi, hn]), coeffAt_rows m F f hi hj n (by omega_using [hn])]
    by_cases h : 32 * i + 4 * n ≤ j ∧ j < 32 * i + 4 * n + 4
    · rw [ite_eq_left h, ite_eq_left (by omega_using [h]), show (j - 32 * i) / 4 = n by omega_using [h],
        show (j - 32 * i) % 4 = j - (32 * i + 4 * n) by omega_using [h]]
    · rw [ite_eq_right h]
      by_cases h' : 32 * i ≤ j ∧ j < 32 * i + 4 * n
      · rw [ite_eq_left h', ite_eq_left (by omega_using [h'])]
      · rw [ite_eq_right h', ite_eq_right (by omega_using [h, h'])]

theorem frame_rows {rs : List Region} {m₀ m : Mem} (h : Frame rs m₀ m) {R : Region} (hR : R ∈ rs) {y : Addr}
    (f : Nat → BitVec 128) (hc : ∀ r < 8, R.Contains (y + BitVec.ofNat 64 (16 * r)) 16) :
    ∀ n ≤ 8, Frame rs m₀ (rows m y f n)
  | 0, _ => h
  | n + 1, hn => (frame_rows h hR f hc n (by omega_using [hn])).write hR _ (hc n (by omega_using [hn]))

theorem rows_eight (m : Mem) (y : Addr) (f : Nat → BitVec 128) : rows m y f 8 =
    (((((((((m.write (y + BitVec.ofNat 64 (16 * 0)) 16 (swapDwords (f 0))).write
      (y + BitVec.ofNat 64 (16 * 1)) 16 (swapDwords (f 1))).write
      (y + BitVec.ofNat 64 (16 * 2)) 16 (swapDwords (f 2))).write
      (y + BitVec.ofNat 64 (16 * 3)) 16 (swapDwords (f 3))).write
      (y + BitVec.ofNat 64 (16 * 4)) 16 (swapDwords (f 4))).write
      (y + BitVec.ofNat 64 (16 * 5)) 16 (swapDwords (f 5))).write
      (y + BitVec.ofNat 64 (16 * 6)) 16 (swapDwords (f 6))).write
      (y + BitVec.ofNat 64 (16 * 7)) 16 (swapDwords (f 7)))) := rfl

end VG.Proof.MlKem.PPC64LE.VRows
