module

public import VerifiedGarbage.Proof.MlDsa.Contract

/-!
# ML-DSA: contracts of the product by a challenge without the NTT

The challenge `c` has `τ` nonzero coefficients, all `±1`, so `c · s` is a sum
of `τ` polynomials `±Xⁱ · s`. The table of `s` (`TableOf`) holds the
coefficients of each as 256 consecutive bytes, a *window*, each plus a
constant `b`; `winOffs c` are the windows' offsets.
-/

@[expose] public section

namespace VG.Proof.MlDsa

open VG VG.Spec VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-- `g 0 + … + g (m - 1)`. -/
def sumNat (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sumNat g m + g m

theorem sumNat_congr {g h : Nat → Nat} : ∀ {m}, (∀ k < m, g k = h k) → sumNat g m = sumNat h m
  | 0, _ => rfl
  | m + 1, e => by rw [sumNat, sumNat, sumNat_congr fun k hk => e k (Nat.lt_succ_of_lt hk), e m (Nat.lt_succ_self m)]

theorem sumNat_add (g : Nat → Nat) (n : Nat) : ∀ m, sumNat g (n + m) = sumNat g n + sumNat (fun i => g (n + i)) m
  | 0 => rfl
  | m + 1 => by rw [← Nat.add_assoc, sumNat, sumNat_add g n m, sumNat, Nat.add_assoc]

theorem sumNat_le {g : Nat → Nat} {b : Nat} : ∀ {m}, (∀ k < m, g k ≤ b) → sumNat g m ≤ m * b
  | 0, _ => Nat.zero_le _
  | m + 1, h => by
    rw [sumNat, Nat.succ_mul]
    exact Nat.add_le_add (sumNat_le fun k hk => h k (Nat.lt_succ_of_lt hk)) (h m (Nat.lt_succ_self m))

/-- Coefficient `j` of the window at offset `i` of the table at `e`. -/
def winByte (m : Mem) (e : Addr) (i j : Nat) : Nat := (m (e + BitVec.ofNat 64 (i + j))).toNat

/-- Coefficient `j` of the sum of the `tau` windows at the offsets at `w`. -/
def winSum (m : Mem) (w e : Addr) (tau j : Nat) : Nat := sumNat (fun i => winByte m e (coeffAt m w i).toNat j) tau

/-- `vg_mldsa_add_windows(f: *mut [u32; 256], w: *const [u32; 61], e: *const [u8; 768], tau: u64, group: u64, bias: u64)`. -/
def addWindowsSig : Sig where
  params := [("f", .array true .u32 256), ("w", .array false .u32 61), ("e", .array false .u8 768),
    ("tau", .int .u64 true), ("group", .int .u64 true), ("bias", .int .u64 true)]

/-- The offsets at `w` are of windows of the table at `e`, and the sums of
`group` windows fit in bytes, and of `tau` in words. -/
structure WinsPre (m : Mem) (w e : Addr) (tau group bias : Nat) : Prop where
  tau0 : 0 < tau
  tau61 : tau ≤ 61
  group0 : 0 < group
  bias : bias ≤ 4096
  off : ∀ i < tau, (coeffAt m w i).toNat ≤ 512
  fits : ∃ b, group * b ≤ 255 ∧ tau * b ≤ 4096 ∧ ∀ i < 768, (m (e + BitVec.ofNat 64 i)).toNat ≤ b

/-- A bound of the bytes of every window. -/
theorem WinsPre.byte_le {m : Mem} {w e : Addr} {tau group bias : Nat} (h : WinsPre m w e tau group bias) :
    ∃ b, group * b ≤ 255 ∧ tau * b ≤ 4096 ∧ ∀ i < tau, ∀ j < 256, winByte m e (coeffAt m w i).toNat j ≤ b := by
  obtain ⟨b, h1, h2, h3⟩ := h.fits
  exact ⟨b, h1, h2, fun i hi j hj => h3 _ (by have := h.off i hi; omega)⟩

theorem WinsPre.sum_le {m : Mem} {w e : Addr} {tau group bias n : Nat} (h : WinsPre m w e tau group bias) (hn : n ≤ tau) :
    ∀ j < 256, winSum m w e n j ≤ 4096 := fun j hj => by
  obtain ⟨b, _, h2, h3⟩ := h.byte_le
  exact Nat.le_trans (sumNat_le fun i hi => h3 i (Nat.lt_of_lt_of_le hi hn) j hj) (Nat.le_trans (Nat.mul_le_mul_right b hn) h2)

theorem WinsPre.group_le {m : Mem} {w e : Addr} {tau group bias n g : Nat} (h : WinsPre m w e tau group bias) (hn : n + g ≤ tau) (hg : g ≤ group) :
    ∀ j < 256, sumNat (fun i => winByte m e (coeffAt m w (n + i)).toNat j) g ≤ 255 := fun j hj => by
  obtain ⟨b, h1, _, h3⟩ := h.byte_le
  exact Nat.le_trans (sumNat_le fun i hi => h3 (n + i) (by omega) j hj) (Nat.le_trans (Nat.mul_le_mul_right b hg) h1)

/-- The preconditions of `vg_mldsa_add_windows`. -/
structure WindowsPre (m : Mem) (f w e : Addr) (tau group bias : Nat) : Prop extends WinsPre m w e tau group bias where
  red : Reduced m f

/-- Adds the sum of `tau` windows of the table at `e`, less `bias`, to the
polynomial at `f`. May leak the offsets of the windows. -/
def addWindowsContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  addWindowsSig.contract A
    (pre := fun f w e tau group bias m => WindowsPre m f w e tau.toNat group.toNat bias.toNat)
    (post := fun f w e tau _group bias m m' _ => ∀ j < 256, (coeffAt m' f j).toNat =
      ((coeffAt m f j).toNat + winSum m w e tau.toNat j + q - bias.toNat) % q)
    (writeArgs := true)
    (stack := stack)
    (leak := some fun _f w _e tau _group _bias m => leakBytes (bytesAt m w (4 * tau.toNat)))

/-- `vg_mldsa_sum_windows(f: *mut [u32; 256], w: *const [u32; 61], e: *const [u8; 768], tau: u64, group: u64, bias: u64)`. -/
def sumWindowsSig : Sig := addWindowsSig

/-- Writes the sum of `tau` windows of the table at `e`, less `bias`, as the
signed coefficients of `f`. May leak the offsets of the windows. -/
def sumWindowsContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  sumWindowsSig.contract A
    (pre := fun _f w e tau group bias m => WinsPre m w e tau.toNat group.toNat bias.toNat)
    (post := fun f w e tau _group bias m m' _ => ∀ j < 256, (coeffAt m' f j).toInt = (winSum m w e tau.toNat j : Int) - bias.toNat)
    (writeArgs := true)
    (stack := stack)
    (leak := some fun _f w _e tau _group _bias m => leakBytes (bytesAt m w (4 * tau.toNat)))

/-- The offsets of the windows of the first `n` coefficients `c` of a challenge. -/
def winOffs (c : Nat → Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => winOffs c n ++ if c n = 0 then [] else [256 - n + if c n = 1 then 0 else 256]

/-- `vg_mldsa_windows(c: *const [u32; 256], w: *mut [u32; 61])`. -/
def windowsSig : Sig where
  params := [("c", .array false .u32 256), ("w", .array true .u32 61)]

/-- The polynomial at `c` is a challenge: its coefficients are 0, 1 and -1, at most 60 of them not 0. -/
structure ChalAt (m : Mem) (c : Addr) : Prop where
  co : ∀ i < 256, (coeffAt m c i).toNat = 0 ∨ (coeffAt m c i).toNat = 1 ∨ (coeffAt m c i).toNat = q - 1
  len : (winOffs (fun i => (coeffAt m c i).toNat) 256).length ≤ 60

/-- Writes the offsets of the windows of the challenge at `c`. May leak them. -/
def windowsContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  windowsSig.contract A
    (pre := fun c _w m => ChalAt m c)
    (post := fun c w m m' _ => ∀ k < (winOffs (fun i => (coeffAt m c i).toNat) 256).length,
      (coeffAt m' w k).toNat = (winOffs (fun i => (coeffAt m c i).toNat) 256).getD k 0)
    (writeArgs := true)
    (stack := stack)
    (leak := some fun c _w m => leakBytes (bytesAt m c 1024))

/-- The constant added to the coefficients in a table: those unpacked for `η` are in `[-tabB η, tabB η]`. -/
def tabB (η : Nat) : Nat := if η = 2 then 5 else 11

/-- The first `n` bytes of the table at `e` of a polynomial with coefficients `s`. -/
def TableOf (n : Nat) (m : Mem) (e : Addr) (b : Nat) (s : Nat → Int) : Prop :=
  ∀ i < n, ((m (e + BitVec.ofNat 64 i)).toNat : Int) = b + if i / 256 % 2 = 0 then -s (i % 256) else s (i % 256)

/-- `vg_mldsa_small_table{η}(v: *const [u8; 32 · bitlen (2 η)], e: *mut [u8; 1024])`. -/
def smallTableSig (η : Nat) : Sig where
  params := [("v", .array false .u8 (32 * bitlen (η + η))), ("e", .array true .u8 1024)]

/-- Writes the table of the polynomial `BitUnpack(v, η, η)`. -/
def smallTableContract (η : Nat) {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  (smallTableSig η).contract A
    (pre := fun _v _e _m => True)
    (post := fun v e m m' _ => TableOf 1024 m' e (tabB η) fun i => (bitUnpack (bytesAt m v (32 * bitlen (η + η))) η η)[i]!)
    (writeArgs := true)
    (stack := stack)

end VG.Proof.MlDsa
