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

/-! ## Two polynomials at once

A table of two polynomials holds a coefficient of each in a byte, one in its lower
half and one in its upper, so that the sums of the windows of both cost what those
of one do. Half a byte holds no constant that makes every coefficient unpacked for
`η = 4` positive (`-11` to `4`): where a table has `-s` it holds `η - s`, and where
it has `s`, `pairMax η - η + s`, and what is added to the sums, a halfword for each
coefficient, makes up for it. -/

/-- The largest value of a packed coefficient. -/
def pairMax (η : Nat) : Nat := if η = 2 then 7 else 15

/-- The windows that a step of `vg_mldsa_sum_windows{η}` adds. -/
def stepWins (η : Nat) : Nat := if η = 2 then 2 else 1

/-- The lower (`i = 0`) or upper half of a byte. -/
def nib (i b : Nat) : Nat := if i = 0 then b % 16 else b / 16

/-- Coefficient `j` of the sum of the first `n` windows of polynomial `i` of the table at `e`. -/
def nibSum (i : Nat) (m : Mem) (w e : Addr) (n j : Nat) : Nat := sumNat (fun k => nib i (winByte m e (coeffAt m w k).toNat j)) n

/-- Halfword `j` at `b`. -/
def halfAt (m : Mem) (b : Addr) (j : Nat) : BitVec 16 := m.readW (b + BitVec.ofNat 64 (2 * j)) 16

/-- `vg_mldsa_sum_windows{η}(f: *mut [u32; 512], w: *const [u32; 61], e: *const [u8; 1024], steps: u64, group: u64, b: *const [u16; 256])`. -/
def sumPairSig : Sig where
  params := [("f", .array true .u32 512), ("w", .array false .u32 61), ("e", .array false .u8 1024),
    ("steps", .int .u64 true), ("group", .int .u64 true), ("b", .array false .u16 256)]

/-- The offsets at `w` are of windows of the table at `e`, the sums of a step's windows fit in half a
byte and those of `group` steps in a byte, and the halfwords at `b` are small. -/
structure PairPre (η : Nat) (m : Mem) (w e b : Addr) (steps group : Nat) : Prop where
  steps0 : 0 < steps
  steps61 : stepWins η * steps ≤ 61
  group0 : 0 < group
  group17 : group ≤ 17
  off : ∀ k < stepWins η * steps, (coeffAt m w k).toNat ≤ 768
  fits : ∀ i < 1024, ∀ h < 2, stepWins η * nib h (m (e + BitVec.ofNat 64 i)).toNat ≤ 15
  base : ∀ j < 256, (halfAt m b j).toNat ≤ 4096

/-- Writes the halfwords at `b` plus the sums of the windows of the two polynomials of the table at
`e`, less 4096, as signed coefficients. May leak the offsets of the windows. -/
def sumPairContract (η : Nat) {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  sumPairSig.contract A
    (pre := fun _f w e steps group b m => PairPre η m w e b steps.toNat group.toNat)
    (post := fun f w e steps _group b m m' _ => ∀ i < 2, ∀ j < 256, (coeffAt m' (f + BitVec.ofNat 64 (1024 * i)) j).toInt =
      ((halfAt m b j).toNat + nibSum i m w e (stepWins η * steps.toNat) j : Nat) - (4096 : Int))
    (writeArgs := true)
    (stack := stack)
    (leak := some fun _f w _e steps _group _b m => leakBytes (bytesAt m w (4 * (stepWins η * steps.toNat))))

/-- The windows of the challenge `c`, among `n` of its coefficients, whose coefficient `j` is one that has `s` and
not `-s` in the table. -/
def flips (c : Nat → Nat) (j : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => flips c j n + if c n = 0 then 0 else if (c n = 1) = (n ≤ j) then 1 else 0

/-- `vg_mldsa_windows(c: *const [u32; 256], w: *mut [u32; 61], b: *mut [u16; 256], base: u64, d: u64)`. -/
def pairWindowsSig : Sig where
  params := [("c", .array false .u32 256), ("w", .array true .u32 61), ("b", .array true .u16 256),
    ("base", .int .u64 true), ("d", .int .u64 true)]

/-- Writes the offsets of the windows of the challenge at `c`, and after them that of a window of zeros, and
to `b` what their sums start from: `base`, less `d` for each window that has `s` and not `-s`. May leak
the challenge. -/
def pairWindowsContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  pairWindowsSig.contract A
    (pre := fun c _w _b base d m => ChalAt m c ∧ base.toNat ≤ 4096 ∧ 60 * d.toNat ≤ base.toNat)
    (post := fun c w b base d m m' _ =>
      (∀ k < (winOffs (fun i => (coeffAt m c i).toNat) 256).length,
        (coeffAt m' w k).toNat = (winOffs (fun i => (coeffAt m c i).toNat) 256).getD k 0) ∧
      (coeffAt m' w (winOffs (fun i => (coeffAt m c i).toNat) 256).length).toNat = 768 ∧
      ∀ j < 256, (halfAt m' b j).toNat = base.toNat - d.toNat * flips (fun i => (coeffAt m c i).toNat) j 256)
    (writeArgs := true)
    (stack := stack)
    (leak := some fun c _w _b _base _d m => leakBytes (bytesAt m c 1024))

/-- `vg_mldsa_small_table{η}(v: *const [u8; 32 · bitlen (2 η)], v': …, e: *mut [u8; 1024])`. -/
def pairTableSig (η : Nat) : Sig where
  params := [("v", .array false .u8 (32 * bitlen (η + η))), ("v'", .array false .u8 (32 * bitlen (η + η))), ("e", .array true .u8 1024)]

/-- What half a byte of the table of `s` holds at `i`. -/
def pairVal (η : Nat) (s : Nat → Int) (i : Nat) : Int :=
  if i / 256 % 2 = 0 then η - s (i % 256) else pairMax η - η + s (i % 256)

/-- The table at `e` of polynomials with coefficients `s 0` and `s 1`, and for `η = 2` a window of zeros. -/
structure PairTab (η : Nat) (m : Mem) (e : Addr) (s : Nat → Nat → Int) : Prop where
  val : ∀ i < 768, ∀ h < 2, (nib h (m (e + BitVec.ofNat 64 i)).toNat : Int) = pairVal η (s h) i
  zero : η = 2 → ∀ i < 256, m (e + BitVec.ofNat 64 (768 + i)) = 0

/-- Writes the table of the polynomials `BitUnpack(v, η, η)` and `BitUnpack(v', η, η)`. -/
def pairTableContract (η : Nat) {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  (pairTableSig η).contract A
    (pre := fun _v _v' _e _m => True)
    (post := fun v v' e m m' _ => PairTab η m' e fun h i =>
      (bitUnpack (bytesAt m (if h = 0 then v else v') (32 * bitlen (η + η))) η η)[i]!)
    (writeArgs := true)
    (stack := stack)

end VG.Proof.MlDsa
