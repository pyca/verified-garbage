module

public import VerifiedGarbage.Impl.Rsa.PPC64LE.InvBatch
public import VerifiedGarbage.Proof.Rsa.PPC64LE.KeyWs
public import VerifiedGarbage.Proof.Mont.Words

/-! # The contract of the batched inverse on PPC64LE

`InvLaw`: what `Impl/Rsa/PPC64LE/InvBatch.lean`'s `core`, `doubledFinish`,
`finish` and `gcd` do, for their callers to use without importing the algebra
of their proofs (`IbInverse.lean`); the registration supplies the instance
(`Instances.lean`).

From `x` in array 0 and an odd `m` in array 8, both below `2^(32 n)` for `n`
in `r11` (`1 ≤ n ≤ w`, and `n + 1 ≤ w` for an odd `n`: the inverse works on
`⌈n / 2⌉ = ν` words of 64 bits), `core` leaves `CoreDone`: `n` in `r10`, `m`
in array 2, `f = ± gcd(x, m)` in array 4 and `a < m` in array 6 with
`a 2^(5 (3 ν + 2)) x ≡ gcd(x, m) (mod m)`. From there `doubledFinish` leaves
`gcd(x, m)` in array 1 and, for `m > 1`, `y < m` with
`y x ≡ gcd(x, m) (mod m)` in array 3, `w` digits each; `finish` leaves `y`
without its doublings, `y 2^(5 (3 ν + 2)) x ≡ gcd(x, m) (mod m)`. Each writes
only arrays 1–7 and 11–14 and the registers `r0` and `r3`–`r12`. `gcd`
leaves only `gcd(x, m)`.
-/

@[expose] public section

namespace VG.Proof.Rsa.PPC64LE

open VG VG.PPC64LE VG.Proof.Mont VG.Proof.Bignum.PPC64LE VG.Proof.Rsa.PPC64LE.Keys
open VG.Proof.Rsa.KeyWorkspace (num)

/-- The arrays the inverse writes. -/
abbrev invBatchArrs : List Nat := [1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14]

/-- The registers the inverse changes. -/
abbrev invBatchRegs : List Reg := [.r10, .r0, .r3, .r4, .r5, .r6, .r7, .r8, .r9, .r11, .r12]

/-- The doublings' count: `5 (3 ν + 2)` for `ν = ⌈n / 2⌉`. -/
abbrev invK (n : Nat) : Nat := 5 * (3 * ((n + 1) / 2) + 2)

/-- What `InvBatch.core` leaves, from `x` and an odd `m`, `ν = ⌈n / 2⌉`
words of 64 bits each: `n` in `r10`, `m` in array 2, `a < m` in array 6, and
`f` in array 4 (modulo `2^(64 (ν + 1))`), with `|f| = gcd(m, x)` and
`a 2^(invK n) x ≡ gcd(m, x) (mod m)`. -/
def CoreDone (t : State) (B : Addr) (w n x m : Nat) : Prop :=
  t.gpr .r10 = BitVec.ofNat 64 n ∧
    wordsVal t.mem B (KeyWorkspace.arr w 2) ((n + 1) / 2 + 1) = m ∧
    wordsVal t.mem B (KeyWorkspace.arr w 6) ((n + 1) / 2 + 1) < m ∧
    (∃ f : Int, (wordsVal t.mem B (KeyWorkspace.arr w 4) ((n + 1) / 2 + 1) : Int) % 2 ^ (64 * ((n + 1) / 2 + 1)) =
      f % 2 ^ (64 * ((n + 1) / 2 + 1)) ∧ f.natAbs = Nat.gcd m x) ∧
    (m : Int) ∣ ((wordsVal t.mem B (KeyWorkspace.arr w 6) ((n + 1) / 2 + 1) * 2 ^ invK n % m : Nat) : Int) * x -
      Nat.gcd m x

theorem CoreDone.congr {t t' : State} {B : Addr} {w n x m : Nat} (h : CoreDone t B w n x m)
    (hr : t'.gpr .r10 = t.gpr .r10) (hm : t'.mem = t.mem) : CoreDone t' B w n x m := by
  unfold CoreDone at h ⊢; rw [hr, hm]; exact h

class InvLaw : Prop where
  core_ok {s : State} {B : Addr} {Z w N n : Nat} (h : Ws s B Z w N) (hN15 : 15 ≤ N) (hN : N ≤ 256)
      (hw : 10 ≤ w) (h11 : s.gpr .r11 = BitVec.ofNat 64 n) (hn1 : 1 ≤ n) (hnw : n ≤ w) (hfit : n + n % 2 ≤ w)
      {x m : Nat} (hx : num s.mem B w 0 = x) (hxn : x < 2 ^ (32 * n)) (hm : num s.mem B w 8 = m)
      (hmn : m < 2 ^ (32 * n)) (hodd : m % 2 = 1) :
      WP isa VG.Impl.Rsa.PPC64LE.InvBatch.core s fun t => Ws t B Z w N ∧
        KeyWorkspace.Keep B w invBatchArrs [] s.mem t.mem ∧ Keep invBatchRegs s t ∧ CoreDone t B w n x m
  doubledFinish_ok {t : State} {B : Addr} {Z w N n : Nat} (h : Ws t B Z w N) (hN15 : 15 ≤ N) (hN : N ≤ 256)
      (hw : 10 ≤ w) (hn1 : 1 ≤ n) (hnw : n ≤ w) (hfit : n + n % 2 ≤ w)
      {x m : Nat} (hmn : m < 2 ^ (32 * n)) (hodd : m % 2 = 1) (hd : CoreDone t B w n x m) :
      WP isa VG.Impl.Rsa.PPC64LE.InvBatch.doubledFinish t fun u => Ws u B Z w N ∧
        KeyWorkspace.Keep B w invBatchArrs [] t.mem u.mem ∧ Keep invBatchRegs t u ∧
        (1 < m → num u.mem B w 1 = Nat.gcd x m ∧
          (m : Int) ∣ (num u.mem B w 3 : Int) * x - num u.mem B w 1 ∧ num u.mem B w 3 < m)
  finish_ok {t : State} {B : Addr} {Z w N n : Nat} (h : Ws t B Z w N) (hN15 : 15 ≤ N) (hN : N ≤ 256)
      (hw : 10 ≤ w) (hn1 : 1 ≤ n) (hnw : n ≤ w) (hfit : n + n % 2 ≤ w)
      {x m : Nat} (hmn : m < 2 ^ (32 * n)) (hodd : m % 2 = 1) (hd : CoreDone t B w n x m) :
      WP isa VG.Impl.Rsa.PPC64LE.InvBatch.finish t fun u => Ws u B Z w N ∧
        KeyWorkspace.Keep B w invBatchArrs [] t.mem u.mem ∧ Keep invBatchRegs t u ∧
        (1 < m → num u.mem B w 1 = Nat.gcd x m ∧
          (m : Int) ∣ ((num u.mem B w 3 * 2 ^ invK n % m : Nat) : Int) * x -
            num u.mem B w 1 ∧ num u.mem B w 3 < m)
  gcd_ok {s : State} {B : Addr} {Z w N n : Nat} (h : Ws s B Z w N) (hN15 : 15 ≤ N) (hN : N ≤ 256)
      (hw : 10 ≤ w) (h11 : s.gpr .r11 = BitVec.ofNat 64 n) (hn1 : 1 ≤ n) (hnw : n ≤ w) (hfit : n + n % 2 ≤ w)
      {x m : Nat} (hx : num s.mem B w 0 = x) (hxn : x < 2 ^ (32 * n)) (hm : num s.mem B w 8 = m)
      (hmn : m < 2 ^ (32 * n)) (hodd : m % 2 = 1) :
      WP isa VG.Impl.Rsa.PPC64LE.InvBatch.gcd s fun t => Ws t B Z w N ∧
        KeyWorkspace.Keep B w invBatchArrs [] s.mem t.mem ∧ Keep invBatchRegs s t ∧
        (1 < m → num t.mem B w 1 = Nat.gcd x m)

end VG.Proof.Rsa.PPC64LE
