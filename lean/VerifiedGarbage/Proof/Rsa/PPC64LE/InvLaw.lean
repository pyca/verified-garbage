module

public import VerifiedGarbage.Impl.Rsa.PPC64LE.InvBatch
public import VerifiedGarbage.Proof.Rsa.PPC64LE.KeyWs

/-! # The contract of the batched inverse on PPC64LE

`InvLaw`: what the functions of `Impl/Rsa/PPC64LE/InvBatch.lean` do, for
their callers to use without importing the algebra of the proofs
(`IbInverse.lean`); the registration supplies the instance.

From `x` in array 0 and an odd `m` in array 8, both below `2^(32 n)` for `n`
in `r11` (`1 ≤ n ≤ w`, and `n + 1 ≤ w` for an odd `n`: the inverse works on
`⌈n / 2⌉` words of 64 bits), `inverseS` leaves `gcd(x, m)` in array 1 and, for
`m > 1`, `y < m` with `y 2^(5 (3 ⌈n / 2⌉ + 2)) x ≡ gcd(x, m) (mod m)` in array
3, `w` digits each, and what `scaleFn` needs to multiply `y` by that power of
2 (`InvReady`). `gcd` leaves only `gcd(x, m)`. They write only arrays 1–7 and
11–14 and the registers `r0` and `r3`–`r12`.
-/

@[expose] public section

namespace VG.Proof.Rsa.PPC64LE

open VG VG.PPC64LE VG.Proof.Bignum.PPC64LE VG.Proof.Rsa.PPC64LE.Keys
open VG.Proof.Mont
open VG.Proof.Rsa.KeyWorkspace (arr num)

/-- The arrays the inverse writes. -/
abbrev invBatchArrs : List Nat := [1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14]

/-- The registers the inverse changes. -/
abbrev invBatchRegs : List Reg := [.r10, .r0, .r3, .r4, .r5, .r6, .r7, .r8, .r9, .r11, .r12]

/-- What `inverseS` leaves for `scaleFn`: `n` in `r10`, `m` in array 2 and `y < m` in
array 6, `⌈n / 2⌉ + 1` words each. -/
structure InvReady (s : State) (B : Addr) (Z w N n m y : Nat) : Prop where
  ws : Ws s B Z w N
  r10 : s.gpr .r10 = BitVec.ofNat 64 n
  mz : wordsVal s.mem B (arr w 2) ((n + 1) / 2 + 1) = m
  a : wordsVal s.mem B (arr w 6) ((n + 1) / 2 + 1) = y
  lt : y < m

class InvLaw : Prop where
  inverseS_ok {s : State} {B : Addr} {Z w N n : Nat} (h : Ws s B Z w N) (hN15 : 15 ≤ N) (hN : N ≤ 256)
      (hw : 10 ≤ w) (h11 : s.gpr .r11 = BitVec.ofNat 64 n) (hn1 : 1 ≤ n) (hnw : n ≤ w) (hfit : n + n % 2 ≤ w)
      {x m : Nat} (hx : num s.mem B w 0 = x) (hxn : x < 2 ^ (32 * n)) (hm : num s.mem B w 8 = m)
      (hmn : m < 2 ^ (32 * n)) (hodd : m % 2 = 1) :
      WP isa VG.Impl.Rsa.PPC64LE.InvBatch.inverseS s fun t => Ws t B Z w N ∧
        KeyWorkspace.Keep B w invBatchArrs [] s.mem t.mem ∧ Keep invBatchRegs s t ∧
        (1 < m → num t.mem B w 1 = Nat.gcd x m ∧
          (m : Int) ∣ ((num t.mem B w 3 * 2 ^ (5 * (3 * ((n + 1) / 2) + 2)) % m : Nat) : Int) * x -
            num t.mem B w 1 ∧ num t.mem B w 3 < m) ∧ InvReady t B Z w N n m (num t.mem B w 3)
  scale_ok {s : State} {B : Addr} {Z w N n m y : Nat} (h : InvReady s B Z w N n m y) (hN15 : 15 ≤ N)
      (hN : N ≤ 256) (hw : 10 ≤ w) (hn1 : 1 ≤ n) (hnw : n ≤ w) (hfit : n + n % 2 ≤ w) (hmn : m < 2 ^ (32 * n)) :
      WP isa VG.Impl.Rsa.PPC64LE.InvBatch.scaleFn s fun t => Ws t B Z w N ∧
        KeyWorkspace.Keep B w invBatchArrs [] s.mem t.mem ∧ Keep invBatchRegs s t ∧
        num t.mem B w 1 = num s.mem B w 1 ∧ num t.mem B w 3 = y * 2 ^ (5 * (3 * ((n + 1) / 2) + 2)) % m
  gcd_ok {s : State} {B : Addr} {Z w N n : Nat} (h : Ws s B Z w N) (hN15 : 15 ≤ N) (hN : N ≤ 256)
      (hw : 10 ≤ w) (h11 : s.gpr .r11 = BitVec.ofNat 64 n) (hn1 : 1 ≤ n) (hnw : n ≤ w) (hfit : n + n % 2 ≤ w)
      {x m : Nat} (hx : num s.mem B w 0 = x) (hxn : x < 2 ^ (32 * n)) (hm : num s.mem B w 8 = m)
      (hmn : m < 2 ^ (32 * n)) (hodd : m % 2 = 1) :
      WP isa VG.Impl.Rsa.PPC64LE.InvBatch.gcd s fun t => Ws t B Z w N ∧
        KeyWorkspace.Keep B w invBatchArrs [] s.mem t.mem ∧ Keep invBatchRegs s t ∧
        (1 < m → num t.mem B w 1 = Nat.gcd x m)

end VG.Proof.Rsa.PPC64LE
