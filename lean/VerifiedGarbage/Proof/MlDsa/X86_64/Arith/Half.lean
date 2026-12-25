module

public import VerifiedGarbage.Proof.MlDsa.SmallContract

/-!
# ML-DSA on x86-64: contracts of products by a challenge with two coefficients in a byte

What `Impl.MlDsa.X86_64.Arith.WindowsZ` explains: the tables of `smallTableH η`
hold in half a byte what the byte tables hold (`TableOf`), less `halfK η` where
it is `b - s`, and `vg_mldsa_windows` writes, for each coefficient, what makes
up for it.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Half

open VG VG.Spec VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlDsa

/-- What the table lacks where it has `-s`. -/
def halfK (η : Nat) : Nat := if η = 2 then 3 else 7

/-- Coefficient `j` of the window at offset `o` of the table at `e`: the lower half of byte `j`, or for `j ≥ 128`
the upper half of byte `j - 128`. -/
def halfByte (m : Mem) (e : Addr) (o j : Nat) : Nat :=
  if j < 128 then winByte m e o j % 16 else winByte m e o (j - 128) / 16

/-- Coefficient `j` of the sum of the `tau` windows at the offsets at `w`. -/
def halfSum (m : Mem) (w e : Addr) (tau j : Nat) : Nat := sumNat (fun i => halfByte m e (coeffAt m w i).toNat j) tau

/-- Where what makes up for the table is, `w` being that of the offsets: for an odd `group`, for the table at its
start, and otherwise for that 256 bytes after it. -/
def extA (w : Addr) (group : Nat) : Addr := w + BitVec.ofNat 64 (if group % 2 = 1 then 1376 else 2400)

/-- `vg_mldsa_add_windows(f: *mut [u32; 256], w: *const [u32; 856], e: *const [u8; 768], tau: u64, group: u64, bias: u64)`,
where the offsets are the first of the words at `w`. -/
def addHalfSig : Sig where
  params := [("f", .array true .u32 256), ("w", .array false .u32 856), ("e", .array false .u8 768),
    ("tau", .int .u64 true), ("group", .int .u64 true), ("bias", .int .u64 true)]

/-- The offsets at `w` are of windows of the table at `e`, and the sums that `group` chooses fit. -/
structure HalfPre (m : Mem) (f w e : Addr) (tau group : Nat) : Prop where
  red : Reduced m f
  off : ∀ i < tau, (coeffAt m w i).toNat ≤ 512
  ext : ∀ j < 256, -4096 ≤ (coeffAt m (extA w group) j).toInt ∧ (coeffAt m (extA w group) j).toInt ≤ 4096
  fits : (16 ≤ group ∧ 4 ≤ tau ∧ tau ≤ 60 ∧ (tau % 4 = 0 ∨ tau % 4 = 3) ∧
      ∀ i < 640, (m (e + BitVec.ofNat 64 i)).toNat % 16 ≤ 7 ∧ (m (e + BitVec.ofNat 64 i)).toNat / 16 ≤ 7) ∨
    (group < 16 ∧ 3 ≤ tau ∧ tau ≤ 49 ∧ tau % 3 ≤ 1)

/-- Adds the sum of `tau` windows of the table at `e`, and the words that make up for it, to the polynomial at `f`.
May leak the offsets of the windows. -/
def addHalfContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  addHalfSig.contract A
    (pre := fun f w e tau group _bias m => HalfPre m f w e tau.toNat group.toNat)
    (post := fun f w e tau group _bias m m' _ => ∀ j < 256, ((coeffAt m' f j).toNat : Int) =
      ((coeffAt m f j).toNat + halfSum m w e tau.toNat j + (coeffAt m (extA w group.toNat) j).toInt) % (q : Int))
    (writeArgs := true)
    (stack := stack)
    (leak := some fun _f w _e tau _group _bias m => leakBytes (bytesAt m w (4 * tau.toNat)))

/-! ## The table -/

/-- Coefficient `p` of the table of `s`: `η - s`, and `tabB η + s` in the second and fourth of the polynomials. -/
def halfV (η : Nat) (s : Nat → Int) (p : Nat) : Int := if p / 256 % 2 = 0 then η - s (p % 256) else tabB η + s (p % 256)

/-- The largest of them. -/
def halfM (η : Nat) : Nat := if η = 2 then 7 else 15

/-- The 896 bytes at `e` are the table of `s`: in the lower half of byte `p` is coefficient `p`, and in the upper
half coefficient `p + 128`. -/
def HalfOf (m : Mem) (e : Addr) (η : Nat) (s : Nat → Int) : Prop := ∀ p < 896,
  (((m (e + BitVec.ofNat 64 p)).toNat % 16 : Nat) : Int) = halfV η s p ∧ (((m (e + BitVec.ofNat 64 p)).toNat / 16 : Nat) : Int) = halfV η s (p + 128) ∧
    (m (e + BitVec.ofNat 64 p)).toNat % 16 ≤ halfM η ∧ (m (e + BitVec.ofNat 64 p)).toNat / 16 ≤ halfM η

/-- Writes the table of the polynomial `BitUnpack(v, η, η)`. -/
def smallTableHalfContract (η : Nat) {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  (smallTableSig η).contract A
    (pre := fun _v _e _m => True)
    (post := fun v e m m' _ => HalfOf m' e η fun i => (bitUnpack (bytesAt m v (32 * bitlen (η + η))) η η)[i]!)
    (writeArgs := true)
    (stack := stack)

/-! ## What makes up for the table -/

/-- The coefficients of the polynomial at `c`. -/
abbrev chalOf (m : Mem) (c : Addr) (i : Nat) : Nat := (coeffAt m c i).toNat

/-- `vg_mldsa_windows(c: *const [u32; 256], w: *mut [u32; 61], b: *mut [u32; 512], tau: u64, k: u64, bias: u64)`. -/
def windowsHalfSig : Sig where
  params := [("c", .array false .u32 256), ("w", .array true .u32 61), ("b", .array true .u32 512),
    ("tau", .int .u64 true), ("k", .int .u64 true), ("bias", .int .u64 true)]

/-- The polynomial at `c` is a challenge with `tau` coefficients that are not 0. -/
structure CntPre (m : Mem) (c : Addr) (tau k bias : Nat) : Prop where
  chal : ChalAt m c
  tau : tau = (winOffs (chalOf m c) 256).length
  k : k ≤ 7
  bias : bias ≤ 1000

/-- Writes the offsets of the windows of the challenge at `c`, and to `b`, for each coefficient, `k` for each window
that has `-s` there, less `bias`, and then `k` for each that has `s`, less `bias`. May leak the challenge. -/
def windowsHalfContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  windowsHalfSig.contract A
    (pre := fun c _w _b tau k bias m => CntPre m c tau.toNat k.toNat bias.toNat)
    (post := fun c w b _tau k bias m m' _ =>
      (∀ i < (winOffs (chalOf m c) 256).length, (coeffAt m' w i).toNat = (winOffs (chalOf m c) 256).getD i 0) ∧
      ∀ j < 256, (coeffAt m' b j).toInt = (k.toNat * ((winOffs (chalOf m c) 256).length - flips (chalOf m c) j 256) : Nat) - (bias.toNat : Int) ∧
        (coeffAt m' b (256 + j)).toInt = (k.toNat * flips (chalOf m c) j 256 : Nat) - (bias.toNat : Int))
    (writeArgs := true)
    (stack := stack)
    (leak := some fun c _w _b _tau _k _bias m => leakBytes (bytesAt m c 1024))

end VG.Proof.MlDsa.X86_64.Half
