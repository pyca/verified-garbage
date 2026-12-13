module

public import VerifiedGarbage.Proof.Ecdsa.X86.CombLays
public import VerifiedGarbage.Proof.Weierstrass.X86.TCombH
public import VerifiedGarbage.Proof.Weierstrass.Unch
import VerifiedGarbage.Proof.Weierstrass.X86.Loop
import VerifiedGarbage.Proof.Weierstrass.X86.TCombC
import VerifiedGarbage.Proof.Weierstrass.X86.Bits
import VerifiedGarbage.Proof.Weierstrass.X86.Copy
import VerifiedGarbage.Proof.Mont.X86.Instr
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Ecdsa.X86.Lays
import VerifiedGarbage.Proof.Ecdsa.X86.Stages
import VerifiedGarbage.Proof.Weierstrass.HambFinal
import VerifiedGarbage.Proof.Weierstrass.CombForm

/-!
# ECDSA on x86 (32-bit): the bits of `B = k + c₀` for Hamburg's comb

Hamburg's comb reads the bits of `B = k + c₀` (`Cfg.hPrep`), which its code
makes from the table of `k`'s bits: `c₀`'s bits to the comb's table (`bits`),
then `hadd`, a loop adding a table of bits (or none) and the carry `ecx` to
it bit by bit (`hadd_ok`): `k`'s bits to the first `64 n`, the carry to the
rest. After `t` bits the sum is `X mod 2^t + Y mod 2^t + cin` (`hS`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86

open VG VG.X86 VG.X86.Wp VG.Impl.Mont.X86 VG.Impl.Mont VG.Impl.Weierstrass.X86 VG.Impl.Weierstrass
  VG.Proof.Mont.X86 VG.Proof.Mont VG.Proof.Weierstrass.X86 VG.Proof.Weierstrass

/-! ## The sum, bit by bit -/

/-- The sum after `t` bits: `X mod 2^t + Y mod 2^t + cin`. -/
abbrev hS (X Y cin t : Nat) : Nat := X % 2 ^ t + Y % 2 ^ t + cin

theorem hS_succ (X Y cin t : Nat) :
    hS X Y cin (t + 1) = hS X Y cin t + (X / 2 ^ t % 2 + Y / 2 ^ t % 2) * 2 ^ t := by
  simp only [hS, Nat.mod_pow_succ]
  rw [Nat.add_mul, Nat.mul_comm (X / 2 ^ t % 2), Nat.mul_comm (Y / 2 ^ t % 2)]
  omega_using []

theorem hS_carry_le (X Y : Nat) {cin : Nat} (hc : cin ≤ 1) (t : Nat) : hS X Y cin t / 2 ^ t ≤ 1 := by
  have h1 := Nat.mod_lt X (Nat.two_pow_pos t)
  have h2 := Nat.mod_lt Y (Nat.two_pow_pos t)
  have : hS X Y cin t < 2 ^ t * 2 := by simp only [hS]; omega_using [h1, h2, hc]
  exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul this)

theorem hS_div (X Y cin t : Nat) :
    hS X Y cin (t + 1) / 2 ^ t = hS X Y cin t / 2 ^ t + (X / 2 ^ t % 2 + Y / 2 ^ t % 2) := by
  rw [hS_succ, Nat.add_mul_div_right _ _ (Nat.two_pow_pos t)]

theorem add_pow_bit (A m : Nat) {t u : Nat} (hu : u < t) : (A + m * 2 ^ t) / 2 ^ u % 2 = A / 2 ^ u % 2 := by
  have e : m * 2 ^ t = m * 2 ^ (t - u - 1) * 2 * 2 ^ u := by
    rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_succ', ← Nat.pow_add]
    congr 2
    omega_using [hu]
  rw [e, Nat.add_mul_div_right _ _ (Nat.two_pow_pos u), Nat.add_mul_mod_self_right]

theorem hS_bitLow (X Y cin : Nat) {t u : Nat} (hu : u < t) :
    (hS X Y cin (t + 1)).testBit u = (hS X Y cin t).testBit u := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hS_succ, add_pow_bit _ _ hu]

theorem hS_bitTop (X Y cin t : Nat) :
    (hS X Y cin (t + 1)).testBit t =
      decide ((hS X Y cin t / 2 ^ t + (X / 2 ^ t % 2 + Y / 2 ^ t % 2)) % 2 = 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, hS_div]

theorem hS_carry (X Y cin t : Nat) :
    hS X Y cin (t + 1) / 2 ^ (t + 1) = (hS X Y cin t / 2 ^ t + (X / 2 ^ t % 2 + Y / 2 ^ t % 2)) / 2 := by
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hS_div]

theorem hS_zero (X Y cin : Nat) : hS X Y cin 0 = cin := by
  simp only [hS, Nat.pow_zero, Nat.mod_one, Nat.zero_add]

/-! ## A bit of the sum -/

/-- `eax = y + x + q`, its halves. -/
theorem haddBits (x y : Bool) {q : Nat} (hq : q ≤ 1) :
    (((if y then 1 else 0 : BitVec 8).setWidth 32 + (if x then 1 else 0 : BitVec 8).setWidth 32 +
        BitVec.ofNat 32 q) >>> 1 = BitVec.ofNat 32 ((x.toNat + y.toNat + q) / 2)) ∧
    (((if y then 1 else 0 : BitVec 8).setWidth 32 + (if x then 1 else 0 : BitVec 8).setWidth 32 +
        BitVec.ofNat 32 q) &&& 1).setWidth 8 =
      (if (x.toNat + y.toNat + q) % 2 = 1 then 1 else 0 : BitVec 8) := by
  obtain rfl | rfl : q = 0 ∨ q = 1 := by omega_using [hq]
  all_goals cases x <;> cases y <;> decide

/-- `eax = y + q`, its halves. -/
theorem haddBits0 (y : Bool) {q : Nat} (hq : q ≤ 1) :
    (((if y then 1 else 0 : BitVec 8).setWidth 32 + BitVec.ofNat 32 q) >>> 1 =
      BitVec.ofNat 32 ((false.toNat + y.toNat + q) / 2)) ∧
    (((if y then 1 else 0 : BitVec 8).setWidth 32 + BitVec.ofNat 32 q) &&& 1).setWidth 8 =
      (if (false.toNat + y.toNat + q) % 2 = 1 then 1 else 0 : BitVec 8) := by
  obtain rfl | rfl : q = 0 ∨ q = 1 := by omega_using [hq]
  all_goals cases y <;> decide

/-- `ebx = edi + (a - b)`. -/
theorem sub_add_ofNat (e : BitVec 32) {a b : Nat} (h : b ≤ a) (ha : a < 2 ^ 32) :
    BitVec.ofNat 32 a - BitVec.ofNat 32 b + e = e + BitVec.ofNat 32 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  have he := e.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega_using [h, ha, he]

/-- What `haddBody` leaves: byte `t = m - 1 - j` of `dst` is bit `0` of
`x + y + q` (`x` the byte of `src`, if any, else `0`; `y` the byte of `dst`;
`q` the carry `ecx`), and `ecx` the carry out. -/
theorem haddBody_ok {s : State} {base : Addr} {size : Nat} {dd : Nat} (hs : Scr s base size dd) {src : Option Nat}
    {dst m j : Nat} (hj : j + 1 ≤ m) (hm : m < 2 ^ 31) (ht : s.gpr .esi = BitVec.ofNat 32 (j + 1))
    (hd : dst + m ≤ size) (hsrc : ∀ a, src = some a → a + m ≤ size)
    {xb yb : Bool} {q : Nat} (hq : q ≤ 1) (hc : s.gpr .ecx = BitVec.ofNat 32 q)
    (hy : s.mem (off base (dst + (m - 1 - j))) = if yb then 1 else 0)
    (hx : ∀ a, src = some a → s.mem (off base (a + (m - 1 - j))) = if xb then 1 else 0)
    (hx0 : src = none → xb = false) :
    WP isa (.block (haddBody src dst m)) s fun s' =>
      s'.gpr .esi = BitVec.ofNat 32 j ∧ s'.zf = some (decide (j = 0)) ∧
      Keeps [.eax, .ebx, .ecx, .edx, .esi] s s' ∧
      s'.gpr .ecx = BitVec.ofNat 32 ((xb.toNat + yb.toNat + q) / 2) ∧
      s'.mem = s.mem.writeW (off base (dst + (m - 1 - j)))
        (if (xb.toNat + yb.toNat + q) % 2 = 1 then 1 else 0 : BitVec 8) := by
  have hn := hs.nowrap
  simp only [haddBody, List.cons_append, List.nil_append]
  refine wp_decCounter (j := j + 1) (by omega_using []) ht fun s₁ c₁ k₁ m₁ => ?_
  rw [Nat.add_sub_cancel] at c₁
  refine wp_movS rfl fun s₂ u₂ _ => ?_
  refine wp_subS rfl fun s₃ u₃ _ => ?_
  refine wp_addS rfl fun s₄ u₄ _ => ?_
  have k₄ : Keeps [.eax, .ebx, .ecx, .edx, .esi] s s₄ :=
    (((k₁.mono (by decide)).widen u₂.keeps).widen u₃.keeps).widen u₄.keeps
  have hs₄ := hs.of_keeps k₄ (by decide)
  have e₄ : s₄.gpr .ebx = s₄.gpr .edi + BitVec.ofNat 32 (m - 1 - j) := by
    rw [u₄.gpr, u₃.gpr, u₂.gpr, u₃.other _ (by decide), u₂.other _ (by decide), c₁,
      u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide)]
    exact sub_add_ofNat _ (by omega_using [hj]) (by omega_using [hm])
  have mem₄ : s₄.mem = s.mem := by rw [u₄.mem, u₃.mem, u₂.mem, m₁]
  have ecx₄ : s₄.gpr .ecx = BitVec.ofNat 32 q := by
    rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), k₁.1 _ (by decide), hc]
  have esi₄ : s₄.gpr .esi = BitVec.ofNat 32 j := by
    rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), c₁]
  refine wp_load8 (hs₄.ea_reg e₄ (d := dst) (by omega_using [hj, hd]))
    (hs₄.read (d := m - 1 - j + dst) (n := 1) (by omega_using [hj, hd])) fun s₅ u₅ => ?_
  have hy₅ : s₅.gpr .eax = (if yb then 1 else 0 : BitVec 8).setWidth 32 := by
    rw [u₅.gpr, mem₄, Nat.add_comm, hy]
  -- The tail: `eax += ecx`, `ecx = eax >> 1`, `eax &= 1`, its byte to `dst`, and `ZF`.
  have tail : ∀ (u : State) (v : BitVec 32), Keeps [.eax, .ebx, .ecx, .edx, .esi] s u → u.mem = s.mem →
      u.gpr .ebx = s₄.gpr .ebx → u.gpr .edi = s₄.gpr .edi → u.gpr .esi = BitVec.ofNat 32 j →
      u.gpr .ecx = BitVec.ofNat 32 q →
      (v + BitVec.ofNat 32 q) >>> 1 = BitVec.ofNat 32 ((xb.toNat + yb.toNat + q) / 2) →
      ((v + BitVec.ofNat 32 q) &&& 1).setWidth 8 =
        (if (xb.toNat + yb.toNat + q) % 2 = 1 then 1 else 0 : BitVec 8) → u.gpr .eax = v →
      WP isa (.block [.alu .add .eax (.reg .ecx), .mov .ecx (.reg .eax), .shift .shr .ecx 1,
        .alu .and .eax (.imm 1), .store8 (at_ .ebx dst) .al, testCounter]) u fun s' =>
        s'.gpr .esi = BitVec.ofNat 32 j ∧ s'.zf = some (decide (j = 0)) ∧
        Keeps [.eax, .ebx, .ecx, .edx, .esi] s s' ∧
        s'.gpr .ecx = BitVec.ofNat 32 ((xb.toNat + yb.toNat + q) / 2) ∧
        s'.mem = s.mem.writeW (off base (dst + (m - 1 - j)))
          (if (xb.toNat + yb.toNat + q) % 2 = 1 then 1 else 0 : BitVec 8) := by
    intro u v ku mu bu du eu cu hsh hand au
    refine wp_addS rfl fun u₁ v₁ _ => ?_
    refine wp_movS rfl fun u₂ v₂ _ => ?_
    refine wp_shr (by decide) fun u₃ v₃ _ => ?_
    refine wp_logicS (.inl rfl) rfl fun u₄ v₄ => ?_
    have ku₄ : Keeps [.eax, .ebx, .ecx, .edx, .esi] s u₄ :=
      (((ku.widen v₁.keeps).widen v₂.keeps).widen v₃.keeps).widen v₄.keeps
    have hu₄ := hs.of_keeps ku₄ (by decide)
    have eb : u₄.gpr .ebx = u₄.gpr .edi + BitVec.ofNat 32 (m - 1 - j) := by
      rw [v₄.other _ (by decide), v₃.other _ (by decide), v₂.other _ (by decide), v₁.other _ (by decide),
        v₄.other _ (by decide), v₃.other _ (by decide), v₂.other _ (by decide), v₁.other _ (by decide), bu, du, e₄]
    have esiu : u₄.gpr .esi = BitVec.ofNat 32 j := by
      rw [v₄.other _ (by decide), v₃.other _ (by decide), v₂.other _ (by decide), v₁.other _ (by decide), eu]
    refine wp_store8 (r := .al) (hu₄.ea_reg eb (d := dst) (by omega_using [hj, hd]))
      (hu₄.write (d := m - 1 - j + dst) (n := 1) (by omega_using [hj, hd])) fun u₅ w₅ => ?_
    refine wp_testCounter (by omega_using [hm, hj]) (by rw [w₅.gpr, esiu]) fun u₆ f₆ z₆ =>
      WP.block_nil ⟨by rw [f₆.gpr, w₅.gpr, esiu], z₆, (ku₄.trans (w₅.keeps _)).trans (f₆.keeps _), ?_, ?_⟩
    · rw [f₆.gpr, w₅.gpr, v₄.other _ (by decide), v₃.gpr, v₂.gpr, v₁.gpr, au, cu]
      exact hsh
    · rw [f₆.mem, w₅.mem, Nat.add_comm (m - 1 - j) dst, v₄.mem, v₃.mem, v₂.mem, v₁.mem, mu]
      congr 1
      show (u₄.gpr .eax).setWidth 8 = _
      rw [v₄.gpr, v₃.other _ (by decide), v₂.other _ (by decide), v₁.gpr, au, cu]
      exact hand
  cases src with
  | none =>
    obtain rfl := hx0 rfl
    refine tail s₅ _ (k₄.widen u₅.keeps) (by rw [u₅.mem, mem₄]) (u₅.other _ (by decide))
      (u₅.other _ (by decide)) (by rw [u₅.other _ (by decide), esi₄]) (by rw [u₅.other _ (by decide), ecx₄])
      (haddBits0 yb hq).1 (haddBits0 yb hq).2 hy₅
  | some a =>
    have ha := hsrc a rfl
    have hs₅ := hs.of_keeps (k₄.widen u₅.keeps) (by decide)
    have e₅ : s₅.gpr .ebx = s₅.gpr .edi + BitVec.ofNat 32 (m - 1 - j) := by
      rw [u₅.other _ (by decide), u₅.other _ (by decide), e₄]
    refine wp_load8 (hs₅.ea_reg e₅ (d := a) (by omega_using [hj, ha]))
      (hs₅.read (d := m - 1 - j + a) (n := 1) (by omega_using [hj, ha])) fun s₆ u₆ => ?_
    refine wp_addS rfl fun s₇ u₇ _ => ?_
    have hx₆ : s₆.gpr .edx = (if xb then 1 else 0 : BitVec 8).setWidth 32 := by
      rw [u₆.gpr, u₅.mem, mem₄, Nat.add_comm, hx a rfl]
    refine tail s₇ _ (((k₄.widen u₅.keeps).widen u₆.keeps).widen u₇.keeps)
      (by rw [u₇.mem, u₆.mem, u₅.mem, mem₄])
      (by rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide)])
      (by rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide)])
      (by rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), esi₄])
      (by rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), ecx₄])
      (haddBits xb yb hq).1 (haddBits xb yb hq).2
      (by rw [u₇.gpr, u₆.other _ (by decide), hy₅, hx₆])

/-! ## The loop -/

/-- `hadd`'s loop at `esi = j`: its first `m - j` bytes at `dst` are the
sum's, the carry in `ecx`, and the others as they were. -/
structure HAInv (base : Addr) (size dst m X Y cin : Nat) (s₀ s : State) (j : Nat) : Prop where
  scr : Scr s base size
  esi : s.gpr .esi = BitVec.ofNat 32 j
  keep : Keeps [.eax, .ebx, .ecx, .edx, .esi] s₀ s
  mem : Outside base dst m s₀.mem s.mem
  ecx : s.gpr .ecx = BitVec.ofNat 32 (hS X Y cin (m - j) / 2 ^ (m - j))
  done : ∀ t < m - j, s.mem (off base (dst + t)) = if (hS X Y cin (m - j)).testBit t then 1 else 0
  rest : ∀ t, m - j ≤ t → t < m → s.mem (off base (dst + t)) = s₀.mem (off base (dst + t))

/-- `hadd src dst m`: the `m` bytes at `dst`, the bits of `Y`, become those
of `X mod 2^m + Y mod 2^m + cin` (`X`'s bits at `src`, or `X = 0`), the carry
out in `ecx`. -/
theorem hadd_ok {s : State} {base : Addr} {size : Nat} {dd : Nat} (hs : Scr s base size dd) {src : Option Nat}
    {dst m X Y cin : Nat} (hm1 : 1 ≤ m) (hm : m < 2 ^ 31) (hd : dst + m ≤ size)
    (hsrc : ∀ a, src = some a → a + m ≤ size ∧ (a + m ≤ dst ∨ dst + m ≤ a))
    (hcin : cin ≤ 1) (hc : s.gpr .ecx = BitVec.ofNat 32 cin)
    (hY : ∀ t < m, s.mem (off base (dst + t)) = if Y.testBit t then 1 else 0)
    (hX : ∀ a, src = some a → ∀ t < m, s.mem (off base (a + t)) = if X.testBit t then 1 else 0)
    (hX0 : src = none → X = 0) :
    WP isa (hadd src dst m) s fun s' =>
      (∀ t < m, s'.mem (off base (dst + t)) = if (hS X Y cin m).testBit t then 1 else 0) ∧
      s'.gpr .ecx = BitVec.ofNat 32 (hS X Y cin m / 2 ^ m) ∧
      Keeps [.eax, .ebx, .ecx, .edx, .esi] s s' ∧ Outside base dst m s.mem s'.mem ∧
      s'.gpr .esi = 0 := by
  have hn := hs.nowrap
  unfold hadd
  have h0 : WP isa (.block [.mov .esi (.imm (BitVec.ofNat 32 m))]) s fun s' =>
      HAInv base size dst m X Y cin s s' m :=
    wp_movS rfl fun s₁ u₁ _ => WP.block_nil ⟨(hs.of_keeps (u₁.keeps.mono
      (rs' := [.eax, .ebx, .ecx, .edx, .esi]) (by decide)) (by decide)).mono (Nat.zero_le _), u₁.gpr, u₁.keeps.mono (by decide),
      by rw [u₁.mem]; exact VG.Proof.Mont.Outside.refl _ _ _ _,
      by rw [u₁.other _ (by decide), Nat.sub_self, hS_zero, Nat.pow_zero, Nat.div_one]; exact hc,
      fun t ht => absurd ht (by omega_using []), fun t _ _ => by rw [u₁.mem]⟩
  refine WP.seq (WP.mono h0 fun s₁ h₁ => ?_)
  refine countLoop_ok (Inv := fun j s' => HAInv base size dst m X Y cin s s' j) (n := m)
    (fun j s' h1 h2 hb => ?_) (fun s' hb => ⟨fun t ht => ?_, ?_, hb.keep, hb.mem, hb.esi⟩) hm1 h₁
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega_using [h1]⟩
    have ht : m - (i + 1) = m - 1 - i := by omega_using [h2]
    have hti : m - i = m - 1 - i + 1 := by omega_using [h2]
    have hq := hS_carry_le X Y hcin (m - 1 - i)
    have hxb : ∀ a, src = some a → s'.mem (off base (a + (m - 1 - i))) =
        if X.testBit (m - 1 - i) then 1 else 0 := by
      intro a ha
      obtain ⟨ha1, ha2⟩ := hsrc a ha
      rw [hb.mem _ (by rw [ofs_off0 base (by omega_using [hn, ha1, h2])]; omega_using [ha2, h2])]
      exact hX a ha _ (by omega_using [h2])
    refine WP.mono (haddBody_ok hb.scr (src := src) (xb := X.testBit (m - 1 - i))
      (yb := Y.testBit (m - 1 - i)) (q := hS X Y cin (m - 1 - i) / 2 ^ (m - 1 - i)) h2 hm hb.esi hd
      (fun a ha => (hsrc a ha).1) hq (by rw [hb.ecx, ht])
      (by rw [hb.rest _ (by omega_using [ht]) (by omega_using [h2])]; exact hY _ (by omega_using [h2]))
      hxb (fun h => by rw [hX0 h]; exact Nat.zero_testBit _)) fun s'' ⟨e', z', k', c', m'⟩ => ?_
    have hw : ∀ t, t ≠ m - 1 - i → t < m → s''.mem (off base (dst + t)) = s'.mem (off base (dst + t)) :=
      fun t h ht' => by
        rw [m']
        exact writeW8_outside _ _ _ (by omega_using [hn, hd, h2]) _
          (by rw [ofs_off0 base (by omega_using [hn, hd, ht'])]; omega_using [h])
    refine ⟨⟨hb.scr.of_keeps k' (by decide), e', hb.keep.trans k', ?_, ?_, ?_, ?_⟩, by rw [z']; rfl⟩ <;>
      try simp only [Nat.add_sub_cancel]
    · rw [m']
      exact hb.mem.trans ((writeW8_outside _ _ _ (by omega_using [hn, hd, h2])).mono
        (by omega_using []) (by omega_using [h2]))
    · rw [c', hti, hS_carry, Nat.toNat_testBit, Nat.toNat_testBit]
      congr 2
      omega_using []
    · intro t ht'
      rw [hti] at ht' ⊢
      rcases Nat.lt_or_ge t (m - 1 - i) with h | h
      · rw [hw t (by omega_using [h]) (by omega_using [h, h2]), hb.done t (by omega_using [h, ht]),
          hS_bitLow _ _ _ h, ht]
      · obtain rfl : t = m - 1 - i := by omega_using [h, ht']
        rw [m', writeW8_self, hS_bitTop, Nat.toNat_testBit, Nat.toNat_testBit]
        simp only [decide_eq_true_eq]
        rw [show X / 2 ^ (m - 1 - i) % 2 + Y / 2 ^ (m - 1 - i) % 2 + hS X Y cin (m - 1 - i) / 2 ^ (m - 1 - i) =
          hS X Y cin (m - 1 - i) / 2 ^ (m - 1 - i) + (X / 2 ^ (m - 1 - i) % 2 + Y / 2 ^ (m - 1 - i) % 2) by
          omega_using []]
    · intro t h1' h2'
      rw [hw t (by omega_using [h1', hti]) h2', hb.rest t (by omega_using [h1', ht]) h2']
  · have := hb.done t (by omega_using [ht])
    rwa [Nat.sub_zero] at this
  · have := hb.ecx
    rwa [Nat.sub_zero] at this

/-! ## The choice of a table of bits -/

/-- `eax = ((x ^ y) & q) ^ y`, `x` and `y` bits and `q` `0` or `1`: `x` if
`q = 1`, else `y`. -/
theorem hselBits (x y : Bool) {q : Nat} (hq : q ≤ 1) :
    ((((if x then 1 else 0 : BitVec 8).setWidth 32 ^^^ (if y then 1 else 0 : BitVec 8).setWidth 32) &&&
        BitVec.ofNat 32 q) ^^^ (if y then 1 else 0 : BitVec 8).setWidth 32).setWidth 8 =
      (if (if q = 1 then x else y) then 1 else 0 : BitVec 8) := by
  obtain rfl | rfl : q = 0 ∨ q = 1 := by omega_using [hq]
  all_goals cases x <;> cases y <;> decide

/-- What `hselBody` leaves: byte `t = m - 1 - j` of `dst` is `x` (its own) if
`ecx = q` is `1`, else `y` (`src`'s). -/
theorem hselBody_ok {s : State} {base : Addr} {size : Nat} {dd : Nat} (hs : Scr s base size dd) {src dst m j : Nat}
    (hj : j + 1 ≤ m) (hm : m < 2 ^ 31) (ht : s.gpr .esi = BitVec.ofNat 32 (j + 1))
    (hd : dst + m ≤ size) (ha : src + m ≤ size)
    {xb yb : Bool} {q : Nat} (hq : q ≤ 1) (hc : s.gpr .ecx = BitVec.ofNat 32 q)
    (hx : s.mem (off base (dst + (m - 1 - j))) = if xb then 1 else 0)
    (hy : s.mem (off base (src + (m - 1 - j))) = if yb then 1 else 0) :
    WP isa (.block (hselBody src dst m)) s fun s' =>
      s'.gpr .esi = BitVec.ofNat 32 j ∧ s'.zf = some (decide (j = 0)) ∧
      Keeps [.eax, .ebx, .edx, .esi] s s' ∧
      s'.mem = s.mem.writeW (off base (dst + (m - 1 - j)))
        (if (if q = 1 then xb else yb) then 1 else 0 : BitVec 8) := by
  have hn := hs.nowrap
  simp only [hselBody]
  refine wp_decCounter (j := j + 1) (by omega_using []) ht fun s₁ c₁ k₁ m₁ => ?_
  rw [Nat.add_sub_cancel] at c₁
  refine wp_movS rfl fun s₂ u₂ _ => ?_
  refine wp_subS rfl fun s₃ u₃ _ => ?_
  refine wp_addS rfl fun s₄ u₄ _ => ?_
  have k₄ : Keeps [.eax, .ebx, .edx, .esi] s s₄ :=
    (((k₁.mono (by decide)).widen u₂.keeps).widen u₃.keeps).widen u₄.keeps
  have hs₄ := hs.of_keeps k₄ (by decide)
  have e₄ : s₄.gpr .ebx = s₄.gpr .edi + BitVec.ofNat 32 (m - 1 - j) := by
    rw [u₄.gpr, u₃.gpr, u₂.gpr, u₃.other _ (by decide), u₂.other _ (by decide), c₁,
      u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide)]
    exact sub_add_ofNat _ (by omega_using [hj]) (by omega_using [hm])
  have mem₄ : s₄.mem = s.mem := by rw [u₄.mem, u₃.mem, u₂.mem, m₁]
  have esi₄ : s₄.gpr .esi = BitVec.ofNat 32 j := by
    rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), c₁]
  refine wp_load8 (hs₄.ea_reg e₄ (d := dst) (by omega_using [hj, hd]))
    (hs₄.read (d := m - 1 - j + dst) (n := 1) (by omega_using [hj, hd])) fun s₅ u₅ => ?_
  have hs₅ := hs.of_keeps (k₄.widen u₅.keeps) (by decide)
  have e₅ : s₅.gpr .ebx = s₅.gpr .edi + BitVec.ofNat 32 (m - 1 - j) := by
    rw [u₅.other _ (by decide), u₅.other _ (by decide), e₄]
  refine wp_load8 (hs₅.ea_reg e₅ (d := src) (by omega_using [hj, ha]))
    (hs₅.read (d := m - 1 - j + src) (n := 1) (by omega_using [hj, ha])) fun s₆ u₆ => ?_
  have hx₆ : s₆.gpr .eax = (if xb then 1 else 0 : BitVec 8).setWidth 32 := by
    rw [u₆.other _ (by decide), u₅.gpr, mem₄, Nat.add_comm, hx]
  have hy₆ : s₆.gpr .edx = (if yb then 1 else 0 : BitVec 8).setWidth 32 := by
    rw [u₆.gpr, u₅.mem, mem₄, Nat.add_comm, hy]
  have hc₆ : s₆.gpr .ecx = BitVec.ofNat 32 q := by
    rw [u₆.other _ (by decide), u₅.other _ (by decide), k₄.1 _ (by decide), hc]
  refine wp_logicS (.inr rfl) rfl fun s₇ u₇ => ?_
  refine wp_logicS (.inl rfl) rfl fun s₈ u₈ => ?_
  refine wp_logicS (.inr rfl) rfl fun s₉ u₉ => ?_
  have k₉ : Keeps [.eax, .ebx, .edx, .esi] s s₉ :=
    ((((k₄.widen u₅.keeps).widen u₆.keeps).widen u₇.keeps).widen u₈.keeps).widen u₉.keeps
  have hs₉ := hs.of_keeps k₉ (by decide)
  have e₉ : s₉.gpr .ebx = s₉.gpr .edi + BitVec.ofNat 32 (m - 1 - j) := by
    rw [u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide),
      u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide), e₅]
  have esi₉ : s₉.gpr .esi = BitVec.ofNat 32 j := by
    rw [u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide),
      u₅.other _ (by decide), esi₄]
  have hv : (s₉.gpr .eax).setWidth 8 = (if (if q = 1 then xb else yb) then 1 else 0 : BitVec 8) := by
    rw [u₉.gpr, u₈.gpr, u₇.gpr, u₈.other _ (by decide), u₇.other _ (by decide), u₇.other _ (by decide),
      hx₆, hy₆, hc₆]
    exact hselBits xb yb hq
  refine wp_store8 (r := .al) (hs₉.ea_reg e₉ (d := dst) (by omega_using [hj, hd]))
    (hs₉.write (d := m - 1 - j + dst) (n := 1) (by omega_using [hj, hd])) fun s₁₀ w₁₀ => ?_
  refine wp_testCounter (by omega_using [hm, hj]) (by rw [w₁₀.gpr, esi₉]) fun s₁₁ f₁₁ z₁₁ =>
    WP.block_nil ⟨by rw [f₁₁.gpr, w₁₀.gpr, esi₉], z₁₁, (k₉.trans (w₁₀.keeps _)).trans (f₁₁.keeps _), ?_⟩
  rw [f₁₁.mem, w₁₀.mem, Nat.add_comm (m - 1 - j) dst, u₉.mem, u₈.mem, u₇.mem, u₆.mem, u₅.mem, mem₄]
  congr 1

/-- `hsel`'s loop at `esi = j`: its first `m - j` bytes at `dst` are the
chosen table's, and the others as they were. -/
structure HSInv (base : Addr) (size dst m X Y q : Nat) (s₀ s : State) (j : Nat) : Prop where
  scr : Scr s base size
  esi : s.gpr .esi = BitVec.ofNat 32 j
  keep : Keeps [.eax, .ebx, .edx, .esi] s₀ s
  mem : Outside base dst m s₀.mem s.mem
  done : ∀ t < m - j, s.mem (off base (dst + t)) = if (if q = 1 then X else Y).testBit t then 1 else 0
  rest : ∀ t, m - j ≤ t → t < m → s.mem (off base (dst + t)) = s₀.mem (off base (dst + t))

/-- `hsel src dst m`: the `m` bytes at `dst`, the bits of `X`, stay if `ecx`
is `1`, else become those of `Y` (at `src`). -/
theorem hsel_ok {s : State} {base : Addr} {size : Nat} {dd : Nat} (hs : Scr s base size dd) {src dst m X Y q : Nat}
    (hm1 : 1 ≤ m) (hm : m < 2 ^ 31) (hd : dst + m ≤ size) (ha : src + m ≤ size)
    (hsep : src + m ≤ dst ∨ dst + m ≤ src) (hq : q ≤ 1) (hc : s.gpr .ecx = BitVec.ofNat 32 q)
    (hX : ∀ t < m, s.mem (off base (dst + t)) = if X.testBit t then 1 else 0)
    (hY : ∀ t < m, s.mem (off base (src + t)) = if Y.testBit t then 1 else 0) :
    WP isa (hsel src dst m) s fun s' =>
      (∀ t < m, s'.mem (off base (dst + t)) = if (if q = 1 then X else Y).testBit t then 1 else 0) ∧
      Keeps [.eax, .ebx, .edx, .esi] s s' ∧ Outside base dst m s.mem s'.mem ∧ s'.gpr .esi = 0 := by
  have hn := hs.nowrap
  unfold hsel
  have h0 : WP isa (.block [.mov .esi (.imm (BitVec.ofNat 32 m))]) s fun s' =>
      HSInv base size dst m X Y q s s' m :=
    wp_movS rfl fun s₁ u₁ _ => WP.block_nil ⟨(hs.of_keeps (u₁.keeps.mono
      (rs' := [.eax, .ebx, .edx, .esi]) (by decide)) (by decide)).mono (Nat.zero_le _), u₁.gpr, u₁.keeps.mono (by decide),
      by rw [u₁.mem]; exact VG.Proof.Mont.Outside.refl _ _ _ _,
      fun t ht => absurd ht (by omega_using []), fun t _ _ => by rw [u₁.mem]⟩
  refine WP.seq (WP.mono h0 fun s₁ h₁ => ?_)
  refine countLoop_ok (Inv := fun j s' => HSInv base size dst m X Y q s s' j) (n := m)
    (fun j s' h1 h2 hb => ?_) (fun s' hb => ⟨fun t ht => ?_, hb.keep, hb.mem, hb.esi⟩) hm1 h₁
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega_using [h1]⟩
    have ht : m - (i + 1) = m - 1 - i := by omega_using [h2]
    have hti : m - i = m - 1 - i + 1 := by omega_using [h2]
    have hyb : s'.mem (off base (src + (m - 1 - i))) = if Y.testBit (m - 1 - i) then 1 else 0 := by
      rw [hb.mem _ (by rw [ofs_off0 base (by omega_using [hn, ha, h2])]; omega_using [hsep, h2])]
      exact hY _ (by omega_using [h2])
    refine WP.mono (hselBody_ok hb.scr (xb := X.testBit (m - 1 - i)) (yb := Y.testBit (m - 1 - i)) h2 hm
      hb.esi hd ha hq (by rw [hb.keep.1 _ (by decide), hc])
      (by rw [hb.rest _ (by omega_using [ht]) (by omega_using [h2])]; exact hX _ (by omega_using [h2]))
      hyb) fun s'' ⟨e', z', k', m'⟩ => ?_
    have hw : ∀ t, t ≠ m - 1 - i → t < m → s''.mem (off base (dst + t)) = s'.mem (off base (dst + t)) :=
      fun t h ht' => by
        rw [m']
        exact writeW8_outside _ _ _ (by omega_using [hn, hd, h2]) _
          (by rw [ofs_off0 base (by omega_using [hn, hd, ht'])]; omega_using [h])
    refine ⟨⟨hb.scr.of_keeps k' (by decide), e', hb.keep.trans k', ?_, ?_, ?_⟩, by rw [z']; rfl⟩ <;>
      try simp only [Nat.add_sub_cancel]
    · rw [m']
      exact hb.mem.trans ((writeW8_outside _ _ _ (by omega_using [hn, hd, h2])).mono
        (by omega_using []) (by omega_using [h2]))
    · intro t ht'
      rw [hti] at ht'
      rcases Nat.lt_or_ge t (m - 1 - i) with h | h
      · rw [hw t (by omega_using [h]) (by omega_using [h, h2]), hb.done t (by omega_using [h, ht])]
      · obtain rfl : t = m - 1 - i := by omega_using [h, ht']
        rw [m', writeW8_self]
        split <;> rfl
    · intro t h1' h2'
      rw [hw t (by omega_using [h1', hti]) h2', hb.rest t (by omega_using [h1', ht]) h2']
  · exact hb.done t (by omega_using [ht])

/-! ## `B = k + c₀` -/

open VG.Impl.Ecdsa.X86

variable {c : Cfg}

theorem hamNc_plain (c : Cfg) (w : Nat) (hr : c.combShort = false) :
    c.hamNc w = (64 * c.n + 2 * w) / (2 * w) := by
  unfold Cfg.hamNc; rw [hr]; simp only [Bool.false_eq_true, ↓reduceIte]

theorem hamNc_short (c : Cfg) (w : Nat) (hr : c.combShort = true) :
    c.hamNc w = (8 * c.C.len + 2 * w - 1) / (2 * w) := by
  unfold Cfg.hamNc; rw [hr]; simp only [↓reduceIte]

/-- Hamburg's comb has more bits than `k`, and at most `2 w` more. -/
theorem hamN_bounds (c : Cfg) {w : Nat} (hw : 1 ≤ w) (hr : c.combShort = false) :
    64 * c.n + 1 ≤ c.hamN w ∧ c.hamN w ≤ 64 * c.n + 2 * w := by
  unfold Cfg.hamN
  rw [hamNc_plain c w hr]
  have hD : 0 < 2 * w := by omega_using [hw]
  rw [Nat.add_div_right _ hD, Nat.mul_succ]
  have h1 := Nat.div_add_mod (64 * c.n) (2 * w)
  have h2 := Nat.mod_lt (64 * c.n) hD
  generalize 2 * w * (64 * c.n / (2 * w)) = Q at h1 ⊢
  omega_using [h1, h2]

/-- For short scalars, Hamburg's comb has at least their `8 len` bits, and
fewer than `2 w` more. -/
theorem hamN_short (c : Cfg) {w : Nat} (hw : 1 ≤ w) (hr : c.combShort = true) :
    8 * c.C.len ≤ c.hamN w ∧ c.hamN w + 1 ≤ 8 * c.C.len + 2 * w := by
  unfold Cfg.hamN
  rw [hamNc_short c w hr]
  have hD : 0 < 2 * w := by omega_using [hw]
  have h1 := Nat.div_add_mod (8 * c.C.len + 2 * w - 1) (2 * w)
  have h2 := Nat.mod_lt (8 * c.C.len + 2 * w - 1) hD
  generalize 2 * w * ((8 * c.C.len + 2 * w - 1) / (2 * w)) = Q at h1 ⊢
  omega_using [h1, h2, hw]

/-- Hamburg's comb has at least one bit, and at most `2 w` more than `k`. -/
theorem hamN_le (hc : CfgOk c) {w : Nat} (hw : 1 ≤ w) :
    1 ≤ c.hamN w ∧ c.hamN w ≤ 64 * c.n + 2 * w := by
  have h8 := hc.len8
  have hl := hc.len_hi
  cases hr : c.combShort
  · obtain ⟨h1, h2⟩ := hamN_bounds c hw hr
    exact ⟨by omega_using [h1], h2⟩
  · obtain ⟨h1, h2⟩ := hamN_short c hw hr
    exact ⟨by omega_using [h1, h8], by omega_using [h2, hl]⟩

/-- Taking `k mod n` first is for short scalars. -/
theorem combRed_short (c : Cfg) (h : c.combRed = true) : c.combShort = true := by
  unfold Cfg.combRed at h
  split at h
  · cases h
  · rw [Bool.and_eq_true] at h; exact h.1

/-- Without `k mod n`, the comb of short scalars has more bits than they do. -/
theorem hamN_noRed {d : CombData} (hcd : c.comb = some d) (hs : c.combShort = true)
    (hr : c.combRed = false) : 8 * c.C.len < c.hamN d.w := by
  unfold Cfg.combRed at hr
  rw [hcd, hs] at hr
  simp only [Bool.true_and, decide_eq_false_iff_not, Nat.not_le] at hr
  exact hr

/-- `B`'s bits: those of `k + C` below `M` are those of `k + C mod 2^M`. -/
theorem sum_low (k C M t : Nat) (ht : t < M) : (k + C).testBit t = (k + C % 2 ^ M).testBit t := by
  have e : k + C = k + C % 2 ^ M + C / 2 ^ M * 2 ^ M := by
    have := Nat.mod_add_div C (2 ^ M)
    rw [Nat.mul_comm] at this
    omega_using [this]
  rw [e, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, add_pow_bit _ _ ht]

/-- `B`'s bits from `M`: those of `(k + C mod 2^M) / 2^M + C / 2^M`. -/
theorem sum_high (k C M t : Nat) :
    (k + C).testBit (t + M) = ((k + C % 2 ^ M) / 2 ^ M + C / 2 ^ M).testBit t := by
  have e : k + C = k + C % 2 ^ M + C / 2 ^ M * 2 ^ M := by
    have := Nat.mod_add_div C (2 ^ M)
    rw [Nat.mul_comm] at this
    omega_using [this]
  rw [← Nat.testBit_div_two_pow, e, Nat.add_mul_div_right _ _ (Nat.two_pow_pos M)]

/-- `c₀ < 2^(N - 1)`. -/
theorem hC0_lt (c : Cfg) {N : Nat} (hN : 1 ≤ N) : c.hC0 N < 2 ^ (N - 1) := by
  unfold Cfg.hC0
  have hp : 2 ^ N = 2 * 2 ^ (N - 1) := by rw [← Nat.pow_succ']; congr 1; omega_using [hN]
  have := Nat.two_pow_pos (N - 1)
  omega_using [hp, this]

/-- `Cfg.hPrep` without `k mod n`: the bits of `B = k + c₀` at `hamBits w`
(`hamN w` of them), from the table of `k`'s bits, writing only the working
space and the bytes from the fourth table of bits. -/
theorem hPrepPlain_ok (hc : CfgOk c) {w : Nat} (hw : 1 ≤ w ∧ w < 9) (hred : c.combRed = false)
    (hsh : c.combShort = false) {s : State} {base : Addr} (hs : Scr s base size c.dep) {k : Nat} (hkl : k < 2 ^ (64 * c.n))
    (ht₀ : ∀ t < 64 * c.n, s.mem (off base (bitsAt c.n 0 + t)) = if k.testBit t then 1 else 0) :
    WP isa (c.hPrep w) s fun s' =>
      (∀ t < c.hamN w, s'.mem (off base (c.hamBits w + t)) =
        if (k + c.hC0 (c.hamN w)).testBit t then 1 else 0) ∧
      Keeps [.eax, .ebx, .ecx, .edx, .esi] s s' ∧
      Unch base [(c.wk, 64 * c.n), (bitsAt c.n 3, 64 * c.n + 68)] s.mem s'.mem ∧ s'.gpr .esi = 0 := by
  have h7 := hc.n10
  have h0 := hc.n0
  have hn := hs.nowrap
  obtain ⟨hN1, hN2⟩ := hamN_bounds c hw.1 hsh
  unfold Cfg.hPrep
  rw [hred, hsh]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hbe : c.hamBits w = bitsAt c.n 3 + (4 - c.hamN w % 4) % 4 := rfl
  generalize c.hamN w = N at hN1 hN2 hbe ⊢
  generalize c.hamBits w = hb at hbe ⊢
  have hb3 : (4 - N % 4) % 4 ≤ 3 := by omega_using []
  obtain e3 : bitsAt c.n 3 = 4096 + (64 * c.n + 4) * 3 := bitsAt_eq c 3
  obtain e0 : bitsAt c.n 0 = 4096 := by rw [bitsAt_eq]; omega_using []
  obtain eDX : c.wk = 4096 - 64 * c.n := wk_eq c
  obtain hsz : size = 8192 := rfl
  have hC0' : c.hC0 N < 2 ^ (N - 1) := hC0_lt c (by omega_using [hN1])
  have hC0 : c.hC0 N < 2 ^ (64 * (c.n + 1)) :=
    Nat.lt_of_lt_of_le hC0' (Nat.pow_le_pow_right (by decide) (by omega_using [hN2, hw.2]))
  generalize c.hC0 N = C0 at hC0 hC0' ⊢
  have hbx : hb + 64 * (c.n + 1) ≤ 8192 := by rw [hbe, e3]; omega_using [h7, hb3]
  have hb0 : bitsAt c.n 0 + 64 * c.n ≤ hb := by rw [hbe, e3, e0]; omega_using []
  -- `c₀` to `DX`, and its bits to `hb`.
  refine WP.seq (WP.mono (setConst_ok hs (n := c.n + 1) (o := c.wk) (x := C0)
    (by rw [eDX, hsz]; omega_using [h7]) hC0) fun s₁ ⟨e₁, k₁, O₁⟩ => ?_)
  have hs₁ := hs.of_keeps k₁ (by decide)
  refine WP.seq (WP.mono (bits_ok hs₁ (n := c.n + 1) (src := c.wk) (dst := hb) (by omega_using [])
    (by rw [eDX, hsz]; omega_using [h7]) (by rw [hsz]; omega_using [hbx]) (.inl (by rw [eDX, hbe, e3]; omega_using [h7])))
    fun s₂ ⟨b₂, k₂, O₂⟩ => ?_)
  rw [e₁] at b₂
  -- `ecx = 0`.
  refine WP.seq (wp_movS rfl fun s₃ u₃ _ => WP.block_nil ?_)
  have k₃ : Keeps [.eax, .ebx, .ecx, .edx, .esi] s s₃ :=
    ((k₁.mono (by decide)).trans (k₂.mono (by decide))).trans (u₃.keeps.mono (by decide))
  have hs₃ := hs.of_keeps k₃ (by decide)
  have mem₃ : s₃.mem = s₂.mem := u₃.mem
  have hY₃ : ∀ t < 64 * c.n, s₃.mem (off base (hb + t)) = if C0.testBit t then 1 else 0 := fun t ht => by
    rw [mem₃]; exact b₂ t (by omega_using [ht])
  have hX₃ : ∀ a, some (bitsAt c.n 0) = some a → ∀ t < 64 * c.n,
      s₃.mem (off base (a + t)) = if k.testBit t then 1 else 0 := by
    intro a ha t ht
    cases ha
    rw [mem₃, O₂ _ (by rw [ofs_off0 base (by omega_using [hn, ht, hb0, hbx])]; omega_using [ht, hb0]),
      O₁ _ (by rw [ofs_off0 base (by omega_using [hn, ht, hb0, hbx])]; rw [eDX, e0]; omega_using [h7, h0])]
    exact ht₀ t ht
  -- `k`'s bits added to the first `64 n`.
  refine WP.seq (WP.mono (hadd_ok hs₃ (src := some (bitsAt c.n 0)) (dst := hb) (m := 64 * c.n) (X := k)
    (Y := C0) (cin := 0) (by omega_using [h0]) (by omega_using [h7]) (by rw [hsz]; omega_using [hbx])
    (fun a ha => by cases ha; exact ⟨by rw [e0, hsz]; omega_using [h7], .inl hb0⟩)
    (by decide) u₃.gpr hY₃ hX₃ (fun h => by cases h)) fun s₄ ⟨b₄, c₄, k₄, O₄, _⟩ => ?_)
  have hs₄ := hs₃.of_keeps k₄ (by decide)
  have hYh : C0 / 2 ^ (64 * c.n) < 2 ^ (N - 64 * c.n) := Nat.div_lt_of_lt_mul (by
    rw [← Nat.pow_add, show 64 * c.n + (N - 64 * c.n) = N by omega_using [hN1]]
    exact Nat.lt_of_lt_of_le hC0' (Nat.pow_le_pow_right (by decide) (by omega_using [])))
  have hY₄ : ∀ t < N - 64 * c.n, s₄.mem (off base (hb + 64 * c.n + t)) =
      if (C0 / 2 ^ (64 * c.n)).testBit t then 1 else 0 := fun t ht => by
    rw [O₄ _ (by rw [ofs_off0 base (by omega_using [hn, ht, hbx, hN2, hw.2])]; omega_using []),
      mem₃, Nat.add_assoc, b₂ (64 * c.n + t) (by omega_using [ht, hN2, hw.2]), Nat.testBit_div_two_pow,
      Nat.add_comm t]
  -- The carry through the rest.
  refine WP.mono (hadd_ok hs₄ (src := none) (dst := hb + 64 * c.n) (m := N - 64 * c.n) (X := 0)
    (Y := C0 / 2 ^ (64 * c.n)) (cin := hS k C0 0 (64 * c.n) / 2 ^ (64 * c.n)) (by omega_using [hN1])
    (by omega_using [hN2, hw.2]) (by rw [hsz]; omega_using [hbx, hN2, hw.2]) (fun a ha => by cases ha)
    (hS_carry_le k C0 (by decide) _) c₄ hY₄ (fun a ha => by cases ha) (fun _ => rfl))
    fun s₅ ⟨b₅, _, k₅, O₅, i₅⟩ => ?_
  refine ⟨fun t ht => ?_, (k₃.trans k₄).trans k₅, ?_, i₅⟩
  · rcases Nat.lt_or_ge t (64 * c.n) with h | h
    · rw [O₅ _ (by rw [ofs_off0 base (by omega_using [hn, ht, hbx, hN2, hw.2])]; omega_using [h]),
        b₄ t h, sum_low k C0 (64 * c.n) t h]
      simp only [hS, Nat.mod_eq_of_lt hkl, Nat.add_zero]
    · obtain ⟨u, rfl⟩ : ∃ u, t = 64 * c.n + u := ⟨t - 64 * c.n, by omega_using [h]⟩
      have hu : u < N - 64 * c.n := by omega_using [ht]
      rw [← Nat.add_assoc, b₅ u hu, Nat.add_comm (64 * c.n) u, sum_high,
        sum_low ((k + C0 % 2 ^ (64 * c.n)) / 2 ^ (64 * c.n)) (C0 / 2 ^ (64 * c.n)) _ u hu]
      simp only [hS, Nat.mod_eq_of_lt hkl, Nat.add_zero, Nat.zero_mod, Nat.zero_add,
        Nat.add_comm (C0 / 2 ^ (64 * c.n) % 2 ^ (N - 64 * c.n))]
  · rw [mem₃] at O₄
    refine (((O₁.unch.trans O₂.unch).trans O₄.unch).trans O₅.unch).cover fun w hw => ?_
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨(c.wk, 64 * c.n), by simp, Nat.le_refl _, by dsimp only; omega_using [h0]⟩
    · exact ⟨(bitsAt c.n 3, 64 * c.n + 68), by simp, by rw [hbe]; omega_using [],
        by rw [hbe]; omega_using [hb3]⟩
    · exact ⟨(bitsAt c.n 3, 64 * c.n + 68), by simp, by rw [hbe]; omega_using [],
        by rw [hbe]; omega_using [hb3]⟩
    · exact ⟨(bitsAt c.n 3, 64 * c.n + 68), by simp, by rw [hbe]; omega_using [],
        by rw [hbe]; omega_using [hb3, hN2, hw.2, hN1]⟩

/-! ## `k mod n` first -/

/-- The carry of `k + (M - n)`: `k ≥ n`. -/
theorem red_carry {k n M : Nat} (hk : k < M) (hn : n ≤ M) :
    (k + (M - n)) / M = if n ≤ k then 1 else 0 := by
  by_cases h : n ≤ k
  · rw [ite_eq_left h]
    exact Nat.div_eq_of_lt_le (by omega_using [hn, h]) (by omega_using [hk, hn, h])
  · rw [ite_eq_right h]
    exact Nat.div_eq_of_lt (by omega_using [hk, hn, h])

/-- The bits below `M` of `k + 2^M - n` if `k ≥ n`, else `k`'s: those of `k - n` or `k`. -/
theorem red_bit {k n M t : Nat} (hn : n ≤ 2 ^ M) (ht : t < M) :
    (if (if n ≤ k then 1 else 0) = 1 then k + (2 ^ M - n) else k).testBit t =
      (if n ≤ k then k - n else k).testBit t := by
  by_cases h : n ≤ k
  · simp only [h, ↓reduceIte]
    rw [show k + (2 ^ M - n) = k - n + 1 * 2 ^ M by omega_using [h, hn], Nat.testBit_eq_decide_div_mod_eq,
      Nat.testBit_eq_decide_div_mod_eq, add_pow_bit _ _ ht]
  · simp only [h, ↓reduceIte, Nat.zero_ne_one]

/-- The bits below `N` of the sum `hadd` leaves without a carry in: those of `a + b`. -/
theorem hS_testBit (a b : Nat) {N t : Nat} (ht : t < N) : (hS a b 0 N).testBit t = (a + b).testBit t := by
  have e : ∀ x, x.testBit t = (x % 2 ^ N).testBit t := fun x => by
    rw [Nat.testBit_mod_two_pow, decide_eq_true ht, Bool.true_and]
  rw [e (hS a b 0 N), e (a + b), hS, Nat.add_zero, ← Nat.add_mod]

/-- `Cfg.prepRed`: the bits of `B = k' + c₀` at `sBits N` (`N` of them), for
`k' = k - n` if `k ≥ n`, else `k`, from the table of `k`'s bits, writing only
the working space and the bytes from the fourth table of bits. -/
theorem prepRed_ok (hc : CfgOk c) {N : Nat} (hN1 : 1 ≤ N) (hNn : N ≤ 64 * c.n) (hn8 : c.n ≤ 8)
    {s : State} {base : Addr} (hs : Scr s base size c.dep) {k : Nat} (hkl : k < 2 ^ (64 * c.n))
    (ht₀ : ∀ t < 64 * c.n, s.mem (off base (bitsAt c.n 0 + t)) = if k.testBit t then 1 else 0) :
    WP isa (c.prepRed N) s fun s' =>
      (∀ t < N, s'.mem (off base (c.sBits N + t)) =
        if ((if c.C.n ≤ k then k - c.C.n else k) + c.hC0 N).testBit t then 1 else 0) ∧
      Keeps [.eax, .ebx, .ecx, .edx, .esi] s s' ∧
      Unch base [(c.wk, 64 * c.n), (bitsAt c.n 3, 64 * c.n + 68)] s.mem s'.mem ∧ s'.gpr .esi = 0 := by
  have h7 := hc.n10
  have h0 := hc.n0
  have hn := hs.nowrap
  have hn3 := hc.n_ge
  have hnl := hc.n_lt
  unfold Cfg.prepRed
  have hbe : c.sBits N = bitsAt c.n 3 + (4 - N % 4) % 4 := rfl
  have hWe : c.hWords = bitsAt c.n 3 + 64 * c.n + 4 := rfl
  generalize c.sBits N = hb at hbe ⊢
  generalize c.hWords = W at hWe ⊢
  have hb3 : (4 - N % 4) % 4 ≤ 3 := by omega_using []
  obtain e3 : bitsAt c.n 3 = 4096 + (64 * c.n + 4) * 3 := bitsAt_eq c 3
  obtain e0 : bitsAt c.n 0 = 4096 := by rw [bitsAt_eq]; omega_using []
  obtain eDX : c.wk = 4096 - 64 * c.n := wk_eq c
  obtain hsz : size = 8192 := rfl
  have hC0' : c.hC0 N < 2 ^ (N - 1) := hC0_lt c hN1
  have hC0 : c.hC0 N < 2 ^ (64 * c.n) :=
    Nat.lt_of_lt_of_le hC0' (Nat.pow_le_pow_right (by decide) (by omega_using [hNn]))
  generalize c.hC0 N = C0 at hC0 hC0' ⊢
  have hbx : hb + 64 * c.n < W := by rw [hbe, hWe]; omega_using [hb3]
  have hW8 : W + 8 * c.n ≤ 8192 := by rw [hWe, e3]; omega_using [hn8]
  have hY : 2 ^ (64 * c.n) - c.C.n < 2 ^ (64 * c.n) := by
    have := Nat.two_pow_pos (64 * c.n); omega_using [hn3, this]
  generalize hKr : (if c.C.n ≤ k then k - c.C.n else k) = Kr
  -- `2^(64 n) - n` to `W`, and its bits to the working space.
  refine WP.seq (WP.mono (setConst_ok hs (n := c.n) (o := W) (x := 2 ^ (64 * c.n) - c.C.n)
    (by rw [hsz]; exact hW8) hY) fun s₁ ⟨e₁, k₁, O₁⟩ => ?_)
  have hs₁ := hs.of_keeps k₁ (by decide)
  refine WP.seq (WP.mono (bits_ok hs₁ (n := c.n) (src := W) (dst := c.wk) h0 (by rw [hsz]; exact hW8)
    (by rw [eDX, hsz]; omega_using [h7]) (.inr (by rw [eDX, hWe, e3]; omega_using [])))
    fun s₂ ⟨b₂, k₂, O₂⟩ => ?_)
  rw [e₁] at b₂
  -- `ecx = 0`.
  refine WP.seq (wp_movS rfl fun s₃ u₃ _ => WP.block_nil ?_)
  have k₃ : Keeps [.eax, .ebx, .ecx, .edx, .esi] s s₃ :=
    ((k₁.mono (by decide)).trans (k₂.mono (by decide))).trans (u₃.keeps.mono (by decide))
  have hs₃ := hs.of_keeps k₃ (by decide)
  have mem₃ : s₃.mem = s₂.mem := u₃.mem
  have hk₃ : ∀ t < 64 * c.n, s₃.mem (off base (bitsAt c.n 0 + t)) = if k.testBit t then 1 else 0 :=
    fun t ht => by
      rw [mem₃, O₂ _ (by rw [ofs_off0 base (by omega_using [hn, ht, hW8, e0])]; rw [eDX, e0]; omega_using [h7, h0]),
        O₁ _ (by rw [ofs_off0 base (by omega_using [hn, ht, hW8, e0])]; rw [hWe, e3, e0]; omega_using [ht])]
      exact ht₀ t ht
  have hY₃ : ∀ t < 64 * c.n, s₃.mem (off base (c.wk + t)) =
      if (2 ^ (64 * c.n) - c.C.n).testBit t then 1 else 0 := fun t ht => by
    rw [mem₃]; exact b₂ t ht
  -- `T = k + 2^(64 n) - n` to the working space, its carry `k ≥ n`.
  refine WP.seq (WP.mono (hadd_ok hs₃ (src := some (bitsAt c.n 0)) (dst := c.wk) (m := 64 * c.n) (X := k)
    (Y := 2 ^ (64 * c.n) - c.C.n) (cin := 0) (by omega_using [h0]) (by omega_using [h7])
    (by rw [eDX, hsz]; omega_using [h7])
    (fun a ha => by cases ha; exact ⟨by rw [e0, hsz]; omega_using [h7], .inr (by rw [eDX, e0]; omega_using [h7])⟩)
    (by decide) u₃.gpr hY₃ (fun a ha => by cases ha; exact hk₃) (fun h => by cases h))
    fun s₄ ⟨b₄, c₄, k₄, O₄, _⟩ => ?_)
  have hs₄ := hs₃.of_keeps k₄ (by decide)
  have hS₄ : hS k (2 ^ (64 * c.n) - c.C.n) 0 (64 * c.n) = k + (2 ^ (64 * c.n) - c.C.n) := by
    simp only [hS, Nat.mod_eq_of_lt hkl, Nat.mod_eq_of_lt hY, Nat.add_zero]
  rw [hS₄] at b₄ c₄
  rw [red_carry hkl (by omega_using [hnl])] at c₄
  have hk₄ : ∀ t < 64 * c.n, s₄.mem (off base (bitsAt c.n 0 + t)) = if k.testBit t then 1 else 0 :=
    fun t ht => by
      rw [O₄ _ (by rw [ofs_off0 base (by omega_using [hn, ht, hW8, e0])]; rw [eDX, e0]; omega_using [h7, h0])]
      exact hk₃ t ht
  -- `k' = T` if `k ≥ n`, else `k`.
  refine WP.seq (WP.mono (hsel_ok hs₄ (src := bitsAt c.n 0) (dst := c.wk) (m := 64 * c.n)
    (X := k + (2 ^ (64 * c.n) - c.C.n)) (Y := k) (q := if c.C.n ≤ k then 1 else 0)
    (by omega_using [h0]) (by omega_using [h7]) (by rw [eDX, hsz]; omega_using [h7])
    (by rw [e0, hsz]; omega_using [h7]) (.inr (by rw [eDX, e0]; omega_using [h7]))
    (by split <;> decide) c₄ b₄ hk₄) fun s₅ ⟨b₅, k₅, O₅, _⟩ => ?_)
  have hs₅ := hs₄.of_keeps k₅ (by decide)
  have hK₅ : ∀ t < 64 * c.n, s₅.mem (off base (c.wk + t)) = if Kr.testBit t then 1 else 0 := fun t ht => by
    rw [b₅ t ht, red_bit (by omega_using [hnl]) ht, hKr]
  -- `c₀` to `W`, and its bits to `hb`.
  refine WP.seq (WP.mono (setConst_ok hs₅ (n := c.n) (o := W) (x := C0) (by rw [hsz]; exact hW8) hC0)
    fun s₆ ⟨e₆, k₆, O₆⟩ => ?_)
  have hs₆ := hs₅.of_keeps k₆ (by decide)
  refine WP.seq (WP.mono (bits_ok hs₆ (n := c.n) (src := W) (dst := hb) h0 (by rw [hsz]; exact hW8)
    (by rw [hsz]; omega_using [hbx, hW8]) (.inr (by omega_using [hbx])))
    fun s₇ ⟨b₇, k₇, O₇⟩ => ?_)
  rw [e₆] at b₇
  -- `ecx = 0`, and `k'` added to `c₀`'s first `N` bits.
  refine WP.seq (wp_movS rfl fun s₈ u₈ _ => WP.block_nil ?_)
  have k₈ : Keeps [.eax, .ebx, .ecx, .edx, .esi] s₃ s₈ :=
    (((k₄.trans (k₅.mono (by decide))).trans (k₆.mono (by decide))).trans (k₇.mono (by decide))).trans
      (u₈.keeps.mono (by decide))
  have hs₈ := hs₃.of_keeps k₈ (by decide)
  have mem₈ : s₈.mem = s₇.mem := u₈.mem
  have hY₈ : ∀ t < N, s₈.mem (off base (hb + t)) = if C0.testBit t then 1 else 0 := fun t ht => by
    rw [mem₈]; exact b₇ t (by omega_using [ht, hNn])
  have hX₈ : ∀ a, some c.wk = some a → ∀ t < N, s₈.mem (off base (a + t)) = if Kr.testBit t then 1 else 0 := by
    intro a ha t ht
    cases ha
    have ho : ofs base (off base (c.wk + t)) = c.wk + t :=
      ofs_off0 base (by rw [eDX]; omega_using [ht, hNn, h7])
    rw [mem₈, O₇ _ (by rw [ho, eDX, hbe, e3]; omega_using [ht, hNn]),
      O₆ _ (by rw [ho, eDX, hWe, e3]; omega_using [ht, hNn])]
    exact hK₅ t (by omega_using [ht, hNn])
  refine WP.mono (hadd_ok hs₈ (src := some c.wk) (dst := hb) (m := N) (X := Kr) (Y := C0) (cin := 0)
    (by omega_using [hN1]) (by omega_using [hNn, h7]) (by rw [hsz]; omega_using [hbx, hW8, hNn])
    (fun a ha => by
      cases ha
      exact ⟨by rw [eDX, hsz]; omega_using [h7, hNn], .inl (by rw [eDX, hbe, e3]; omega_using [hNn])⟩)
    (by decide) u₈.gpr hY₈ hX₈ (fun h => by cases h)) fun s₉ ⟨b₉, _, k₉, O₉, i₉⟩ => ?_
  refine ⟨fun t ht => by rw [b₉ t ht, hS_testBit _ _ ht], (k₃.trans k₈).trans k₉, ?_, i₉⟩
  rw [mem₃] at O₄
  rw [mem₈] at O₉
  refine ((((((O₁.unch.trans O₂.unch).trans O₄.unch).trans O₅.unch).trans O₆.unch).trans O₇.unch).trans
    O₉.unch).cover fun v hv => ?_
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(bitsAt c.n 3, 64 * c.n + 68), by simp, by rw [hWe]; omega_using [],
      by rw [hWe]; omega_using [hn8]⟩
  · exact ⟨(c.wk, 64 * c.n), by simp, Nat.le_refl _, Nat.le_refl _⟩
  · exact ⟨(c.wk, 64 * c.n), by simp, Nat.le_refl _, Nat.le_refl _⟩
  · exact ⟨(c.wk, 64 * c.n), by simp, Nat.le_refl _, Nat.le_refl _⟩
  · exact ⟨(bitsAt c.n 3, 64 * c.n + 68), by simp, by rw [hWe]; omega_using [],
      by rw [hWe]; omega_using [hn8]⟩
  · exact ⟨(bitsAt c.n 3, 64 * c.n + 68), by simp, by rw [hbe]; omega_using [],
      by rw [hbe]; omega_using [hb3]⟩
  · exact ⟨(bitsAt c.n 3, 64 * c.n + 68), by simp, by rw [hbe]; omega_using [],
      by rw [hbe]; omega_using [hb3, hNn]⟩

/-- `Cfg.hPrep` with `k mod n` first (`combRed`): `prepRed_ok`, for its `N`
bits. -/
theorem hPrepRed_ok (hc : CfgOk c) {w : Nat} (hw : 1 ≤ w ∧ w < 9) (hred : c.combRed = true)
    (hr : c.n ≤ 8 ∧ 8 * c.C.len + 2 * w ≤ 64 * c.n + 1)
    {s : State} {base : Addr} (hs : Scr s base size c.dep) {k : Nat} (hkl : k < 2 ^ (64 * c.n))
    (ht₀ : ∀ t < 64 * c.n, s.mem (off base (bitsAt c.n 0 + t)) = if k.testBit t then 1 else 0) :
    WP isa (c.hPrep w) s fun s' =>
      (∀ t < c.hamN w, s'.mem (off base (c.hamBits w + t)) =
        if ((if c.C.n ≤ k then k - c.C.n else k) + c.hC0 (c.hamN w)).testBit t then 1 else 0) ∧
      Keeps [.eax, .ebx, .ecx, .edx, .esi] s s' ∧
      Unch base [(c.wk, 64 * c.n), (bitsAt c.n 3, 64 * c.n + 68)] s.mem s'.mem ∧ s'.gpr .esi = 0 := by
  have h8 := hc.len8
  obtain ⟨hN1, hN2⟩ := hamN_short c hw.1 (combRed_short c hred)
  unfold Cfg.hPrep
  rw [hred]
  simp only [↓reduceIte]
  exact prepRed_ok hc (by omega_using [hN1, h8]) (by omega_using [hN2, hr.2]) hr.1 hs hkl ht₀

/-- `Cfg.sPrep`: `prepRed_ok`'s `N` bits of `B`, and a zero past them: the
bits of `B mod 2^N`. -/
theorem sPrep_ok (hc : CfgOk c) {N : Nat} (hN1 : 1 ≤ N) (hNn : N ≤ 64 * c.n) (hn8 : c.n ≤ 8)
    {s : State} {base : Addr} (hs : Scr s base size c.dep) {k : Nat} (hkl : k < 2 ^ (64 * c.n))
    (ht₀ : ∀ t < 64 * c.n, s.mem (off base (bitsAt c.n 0 + t)) = if k.testBit t then 1 else 0) :
    WP isa (c.sPrep N) s fun s' =>
      (∀ t < N + 1, s'.mem (off base (c.sBits N + t)) =
        if (((if c.C.n ≤ k then k - c.C.n else k) + c.hC0 N) % 2 ^ N).testBit t then 1 else 0) ∧
      Keeps [.eax, .ebx, .ecx, .edx, .esi] s s' ∧
      Unch base [(c.wk, 64 * c.n), (bitsAt c.n 3, 64 * c.n + 68)] s.mem s'.mem ∧ s'.gpr .esi = 0 := by
  have h7 := hc.n10
  have hn := hs.nowrap
  obtain e3 : bitsAt c.n 3 = 4096 + (64 * c.n + 4) * 3 := bitsAt_eq c 3
  obtain hsz : size = 8192 := rfl
  have hbe : c.sBits N = bitsAt c.n 3 + (4 - N % 4) % 4 := rfl
  have hb3 : (4 - N % 4) % 4 ≤ 3 := by omega_using []
  have hsb : c.sBits N + N + 1 ≤ bitsAt c.n 3 + (64 * c.n + 68) := by rw [hbe]; omega_using [hb3, hNn]
  have hs8 : c.sBits N + N + 1 ≤ size := by rw [hsz]; omega_using [hsb, e3, h7]
  unfold Cfg.sPrep
  refine WP.seq (WP.mono (prepRed_ok hc hN1 hNn hn8 hs hkl ht₀) fun s₁ ⟨b₁, k₁, U₁, i₁⟩ => ?_)
  have hs₁ := hs.of_keeps k₁ (by decide)
  refine wp_movi fun s₂ u₂ => ?_
  have hs₂ := hs₁.of_keeps u₂.keeps (by decide)
  refine wp_store8 (r := .al) (hs₂.ea (d := c.sBits N + N) (by omega_using [hs8]))
    (hs₂.write (d := c.sBits N + N) (n := 1) hs8) fun s₃ w₃ => WP.block_nil ⟨fun t ht => ?_, ?_, ?_,
      by rw [w₃.gpr, u₂.other _ (by decide), i₁]⟩
  · by_cases htN : t = N
    · subst htN
      rw [w₃.mem, writeW8_self, Nat.testBit_mod_two_pow, decide_eq_false (Nat.lt_irrefl _), Bool.false_and]
      change (s₂.gpr .eax).setWidth 8 = _
      rw [u₂.gpr]; rfl
    · rw [w₃.mem, writeW8_outside s₂.mem base (d := c.sBits N + N) _ (by omega_using [hs8, hn]) _
        (.inl (by rw [ofs_off0 base (by omega_using [hs8, hn, ht])]; omega_using [htN, ht])), u₂.mem,
        Nat.testBit_mod_two_pow, decide_eq_true (show t < N by omega_using [ht, htN]), Bool.true_and]
      exact b₁ t (by omega_using [ht, htN])
  · exact (k₁.trans ((u₂.keeps.mono (by decide)).trans (w₃.keeps _))).mono (by decide)
  · refine (U₁.trans (show Unch base [(c.sBits N + N, 1)] s₁.mem s₃.mem from fun x hx => by
      have h := hx _ (List.mem_singleton_self _)
      dsimp only at h
      rw [w₃.mem, writeW8_outside s₂.mem base (d := c.sBits N + N) _ (by omega_using [hs8, hn]) _ h,
        u₂.mem])).cover
      fun v hv => ?_
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨(c.wk, 64 * c.n), by simp, Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨(bitsAt c.n 3, 64 * c.n + 68), by simp, Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨(bitsAt c.n 3, 64 * c.n + 68), by simp, by rw [hbe]; omega_using [], by omega_using [hsb]⟩

/-- `Cfg.hPrep` for short scalars without `k mod n`: the bits of `B = k + c₀`
at `hamBits w` (`hamN w` of them), from the table of `k`'s bits, writing only
the working space and the bytes from the fourth table of bits. -/
theorem hPrepShort_ok (hc : CfgOk c) {w : Nat} (hw : 1 ≤ w ∧ w < 9) (hred : c.combRed = false)
    (hsh : c.combShort = true) (hlen : 8 * c.C.len + 2 * w ≤ 64 * c.n + 1)
    {s : State} {base : Addr} (hs : Scr s base size c.dep) {k : Nat}
    (ht₀ : ∀ t < 64 * c.n, s.mem (off base (bitsAt c.n 0 + t)) = if k.testBit t then 1 else 0) :
    WP isa (c.hPrep w) s fun s' =>
      (∀ t < c.hamN w, s'.mem (off base (c.hamBits w + t)) =
        if (k + c.hC0 (c.hamN w)).testBit t then 1 else 0) ∧
      Keeps [.eax, .ebx, .ecx, .edx, .esi] s s' ∧
      Unch base [(c.wk, 64 * c.n), (bitsAt c.n 3, 64 * c.n + 68)] s.mem s'.mem ∧ s'.gpr .esi = 0 := by
  have h7 := hc.n10
  have h0 := hc.n0
  have hn := hs.nowrap
  have h8 := hc.len8
  obtain ⟨hN1, hN2⟩ := hamN_short c hw.1 hsh
  unfold Cfg.hPrep
  rw [hred, hsh]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hbe : c.hamBits w = bitsAt c.n 3 + (4 - c.hamN w % 4) % 4 := rfl
  generalize c.hamN w = N at hN1 hN2 hbe ⊢
  generalize c.hamBits w = hb at hbe ⊢
  have hb3 : (4 - N % 4) % 4 ≤ 3 := by omega_using []
  obtain e3 : bitsAt c.n 3 = 4096 + (64 * c.n + 4) * 3 := bitsAt_eq c 3
  obtain e0 : bitsAt c.n 0 = 4096 := by rw [bitsAt_eq]; omega_using []
  obtain eDX : c.wk = 4096 - 64 * c.n := wk_eq c
  obtain hsz : size = 8192 := rfl
  have hNn : N ≤ 64 * c.n := by omega_using [hN2, hlen]
  have hC0' : c.hC0 N < 2 ^ (N - 1) := hC0_lt c (by omega_using [hN1, h8])
  have hC0 : c.hC0 N < 2 ^ (64 * c.n) :=
    Nat.lt_of_lt_of_le hC0' (Nat.pow_le_pow_right (by decide) (by omega_using [hNn]))
  generalize c.hC0 N = C0 at hC0 hC0' ⊢
  have hbx : hb + 64 * c.n ≤ bitsAt c.n 3 + (64 * c.n + 68) := by rw [hbe]; omega_using [hb3]
  have hb8 : hb + 64 * c.n ≤ 8192 := by rw [hbe, e3]; omega_using [hb3, h7]
  -- `c₀` to the working space, and its bits to `hb`.
  refine WP.seq (WP.mono (setConst_ok hs (n := c.n) (o := c.wk) (x := C0)
    (by rw [eDX, hsz]; omega_using [h7]) hC0) fun s₁ ⟨e₁, k₁, O₁⟩ => ?_)
  have hs₁ := hs.of_keeps k₁ (by decide)
  refine WP.seq (WP.mono (bits_ok hs₁ (n := c.n) (src := c.wk) (dst := hb) h0
    (by rw [eDX, hsz]; omega_using [h7]) (by rw [hsz]; exact hb8)
    (.inl (by rw [eDX, hbe, e3]; omega_using [h7]))) fun s₂ ⟨b₂, k₂, O₂⟩ => ?_)
  rw [e₁] at b₂
  -- `ecx = 0`, and `k`'s first `N` bits added.
  refine WP.seq (wp_movS rfl fun s₃ u₃ _ => WP.block_nil ?_)
  have k₃ : Keeps [.eax, .ebx, .ecx, .edx, .esi] s s₃ :=
    ((k₁.mono (by decide)).trans (k₂.mono (by decide))).trans (u₃.keeps.mono (by decide))
  have hs₃ := hs.of_keeps k₃ (by decide)
  have mem₃ : s₃.mem = s₂.mem := u₃.mem
  have hY₃ : ∀ t < N, s₃.mem (off base (hb + t)) = if C0.testBit t then 1 else 0 := fun t ht => by
    rw [mem₃]; exact b₂ t (by omega_using [ht, hNn])
  have hX₃ : ∀ a, some (bitsAt c.n 0) = some a → ∀ t < N,
      s₃.mem (off base (a + t)) = if k.testBit t then 1 else 0 := by
    intro a ha t ht
    cases ha
    have ho : ofs base (off base (bitsAt c.n 0 + t)) = bitsAt c.n 0 + t :=
      ofs_off0 base (by rw [e0]; omega_using [ht, hNn, h7])
    rw [mem₃, O₂ _ (by rw [ho, e0, hbe, e3]; omega_using [ht, hNn]),
      O₁ _ (by rw [ho, e0, eDX]; omega_using [h7, h0])]
    exact ht₀ t (by omega_using [ht, hNn])
  refine WP.mono (hadd_ok hs₃ (src := some (bitsAt c.n 0)) (dst := hb) (m := N) (X := k) (Y := C0) (cin := 0)
    (by omega_using [hN1, h8]) (by omega_using [hNn, h7]) (by rw [hsz]; omega_using [hb8, hNn])
    (fun a ha => by
      cases ha
      exact ⟨by rw [e0, hsz]; omega_using [h7, hNn], .inl (by rw [e0, hbe, e3]; omega_using [hNn])⟩)
    (by decide) u₃.gpr hY₃ hX₃ (fun h => by cases h)) fun s₄ ⟨b₄, _, k₄, O₄, i₄⟩ => ?_
  refine ⟨fun t ht => by rw [b₄ t ht, hS_testBit _ _ ht], k₃.trans k₄, ?_, i₄⟩
  rw [mem₃] at O₄
  refine ((O₁.unch.trans O₂.unch).trans O₄.unch).cover fun v hv => ?_
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact ⟨(c.wk, 64 * c.n), by simp, Nat.le_refl _, by dsimp only; omega_using [h7]⟩
  · exact ⟨(bitsAt c.n 3, 64 * c.n + 68), by simp, by rw [hbe]; omega_using [], hbx⟩
  · exact ⟨(bitsAt c.n 3, 64 * c.n + 68), by simp, by rw [hbe]; omega_using [],
      by dsimp only; omega_using [hbx, hNn]⟩

/-- What `Cfg.hPrep` adds `c₀` to: `k`, or, where the comb takes `k mod n`
first (`combRed`), `k - n` if `k ≥ n`, else `k`. -/
def hKv (c : Cfg) (k : Nat) : Nat := if c.combRed then (if c.C.n ≤ k then k - c.C.n else k) else k

/-- `Cfg.hPrep`: the bits of `B = k' + c₀` at `hamBits w` (`hamN w` of them),
`k' = hKv c k`, from the table of `k`'s bits, writing only the working space
and the bytes from the fourth table of bits. -/
theorem hPrep_ok (hc : CfgOk c) {w : Nat} (hw : 1 ≤ w ∧ w < 9)
    (hsh : c.combShort = true → 8 * c.C.len + 2 * w ≤ 64 * c.n + 1) (hr : c.combRed = true → c.n ≤ 8)
    {s : State} {base : Addr} (hs : Scr s base size c.dep) {k : Nat} (hkl : k < 2 ^ (64 * c.n))
    (ht₀ : ∀ t < 64 * c.n, s.mem (off base (bitsAt c.n 0 + t)) = if k.testBit t then 1 else 0) :
    WP isa (c.hPrep w) s fun s' =>
      (∀ t < c.hamN w, s'.mem (off base (c.hamBits w + t)) =
        if (hKv c k + c.hC0 (c.hamN w)).testBit t then 1 else 0) ∧
      Keeps [.eax, .ebx, .ecx, .edx, .esi] s s' ∧
      Unch base [(c.wk, 64 * c.n), (bitsAt c.n 3, 64 * c.n + 68)] s.mem s'.mem ∧ s'.gpr .esi = 0 := by
  unfold hKv
  cases hred : c.combRed
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hs' : c.combShort
    · exact hPrepPlain_ok hc hw hred hs' hs hkl ht₀
    · exact hPrepShort_ok hc hw hred hs' (hsh hs') hs ht₀
  · simp only [↓reduceIte]
    exact hPrepRed_ok hc hw hred ⟨hr hred, hsh (combRed_short c hred)⟩ hs hkl ht₀

/-! ## The comb's layout -/

open VG.Proof.Weierstrass.X86.TCombH Spec.Weierstrass

/-- What `Cfg.hPrep` writes. -/
abbrev hPrepW (c : Cfg) : List (Nat × Nat) := [(c.wk, 64 * c.n), (bitsAt c.n 3, 64 * c.n + 68)]

/-- A slot is apart from what `Cfg.hPrep` writes. -/
theorem apart_hPrepW (hc : CfgOk c) {i : Nat} (hi : i < 45) :
    ∀ w ∈ hPrepW c, c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i := by
  have h7 := hc.n10
  have h1 := sl_below_wk c hi
  have h2 := wk_below_bits c 3
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> exact .inl (by dsimp only; omega_using [h1, h2])

theorem hcombW_eq (c : Cfg) (d : CombData) : combW (c.hcombCfg d).toComb = slW c [RX, RY, RZ, TX, TY, TZ, PT,
    T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP] := rfl

theorem hcombSlots_eq (c : Cfg) (d : CombData) : combSlots (c.hcombCfg d).toComb = [AP, EM, ZERO, RX, RY,
    RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ].map c.sl := rfl

theorem hamNc_bounds (hc : CfgOk c) {w : Nat} (hw : 1 ≤ w) :
    1 ≤ c.hamNc w ∧ 2 * c.hamNc w ≤ c.hamN w := by
  have hD : 0 < 2 * w := by omega_using [hw]
  refine ⟨?_, ?_⟩
  · cases hr : c.combShort
    · rw [hamNc_plain c w hr, Nat.add_div_right _ hD]; omega_using []
    · rw [hamNc_short c w hr]
      have h8 := hc.len8
      exact (Nat.le_div_iff_mul_le hD).2 (by omega_using [h8])
  · unfold Cfg.hamN
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ (by omega_using [hw]))

theorem hamN_eq (c : Cfg) (w : Nat) : c.hamN w = w * (2 * c.hamNc w) := by
  unfold Cfg.hamN; ac_rfl

theorem hcombLay {d : CombData} (hc : CfgOk c) (hw : 1 ≤ d.w ∧ d.w < 9) :
    TCombLay (c.hcombCfg d) size := by
  have hn := hc.n0
  have h7 := hc.n10
  obtain ⟨hN1, hN2⟩ := hamN_le hc hw.1
  obtain ⟨hJ1, hJN⟩ := hamNc_bounds hc (w := d.w) hw.1
  have hJ : (c.hcombCfg d).toComb.J = 2 * c.hamNc d.w := by rw [TCombCfg.toComb_J]; rfl
  have hz : (c.hcombCfg d).zw = 0 := by
    show (d.w * (2 * c.hamNc d.w) - c.hamN d.w + 3) / 4 = 0
    rw [← hamN_eq]; omega_using []
  have hbits : (c.hcombCfg d).bits = bitsAt c.n 3 + (4 - c.hamN d.w % 4) % 4 := rfl
  have hk : (c.hcombCfg d).kbytes = c.hamN d.w := rfl
  have e3 := bitsAt_eq c 3
  have hl : ∀ i ∈ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP], i < 45 := by decide
  have hl' : ∀ i ∈ [AP, EM, ZERO, RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ], i < 45 := by
    decide
  have hlay : CombLay (c.hcombCfg d).toComb size := by
    refine ⟨?_, rcbApart_of hn (lw := [T0, T1, T2, T3, T4, T5, DX, DY, DZ])
        (lr := [AP, EM, RX, RY, RZ, TX, TY, TZ]) rfl rfl (by decide) (by decide), ?_,
      map_sl_nodup hn (l := [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ])
        (by decide), ⟨by rw [hJ]; omega_using [hJ1], by rw [hJ]; omega_using [h7, hJN, hN2, hw.2]⟩,
      ?_, ?_, ?_⟩
    · exact lay_map hc rfl rfl rfl (l := [AP, EM, ZERO, RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3,
        T4, T5, DX, DY, DZ]) (by decide)
    · exact map_sl_disj hn (l₁ := [AP, EM, ZERO])
        (l₂ := [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ]) (by decide)
    · rw [hJ]; show c.wk + 4 * (2 * c.hamNc d.w) ≤ 8192; rw [wk_eq]; omega_using [h7, hJN, hN2, hw.2]
    · show c.wk + 3 < 4096; rw [wk_eq]; omega_using [hn]
    · intro w hw
      rw [hcombW_eq] at hw
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
      exact Or.inr (sl_below_wk c (hl i hi))
  refine ⟨hlay, rfl, ?_, sl_below_wk c (i := MP) (by decide),
    sl_below_wk c (i := TMP) (by decide), .inr ?_, (by change 64 ≤ 8192; decide),
    ?_, ?_, ?_, hw, by rw [hk]; exact Nat.le_of_eq (hamN_eq c d.w), ?_, ?_, ?_, ?_,
    ⟨hn, show c.n ≤ 12 by omega_using [h7]⟩, ?_, ?_⟩
  · intro x hx
    rw [hcombSlots_eq] at hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact sl_below_wk c (hl' i hi)
  · rw [hbits]; have := wk_below_bits c 3; exact Nat.le_trans this (Nat.le_add_right _ _)
  · intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact .inl (by change 64 ≤ c.sl MP; rw [sl_eq]; omega_using [])
    · exact .inl (by change 64 ≤ c.sl TMP; rw [sl_eq]; omega_using [])
    · rw [hcombSlots_eq] at hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact .inl (by change 64 ≤ c.sl i; rw [sl_eq]; omega_using [])
  · change 64 ≤ c.wk; rw [wk_eq]; omega_using [h7]
  · exact .inl (by change 64 ≤ (c.hcombCfg d).bits; rw [hbits, e3]; omega_using [])
  · rw [hbits, hk, hz, e3]; change _ ≤ 8192; omega_using [h7, hN2, hw.2]
  · rw [hbits, hk, e3]; omega_using []
  · intro w hw
    rw [hcombW_eq] at hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    exact .inr (by rw [hbits]; exact sl_below_bits c (hl i hi) 3 _)
  · intro x hx
    rw [hbits, hk]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inr (Nat.le_trans (sl_below_bits c (i := MP) (by decide) 3 ((4 - c.hamN d.w % 4) % 4))
        (Nat.le_add_right _ _))
    · rw [hcombSlots_eq] at hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact .inr (Nat.le_trans (sl_below_bits c (hl' i hi) 3 ((4 - c.hamN d.w % 4) % 4))
        (Nat.le_add_right _ _))
  · show 64 + 8 * c.n * 21 = 64 + 8 * c.n * 20 + 8 * c.n
    rw [Nat.mul_succ]; omega_using []
  · show 16 * c.n * 2 ^ (d.w - 1) < 2 ^ 31
    have : 2 ^ (d.w - 1) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega_using [hw.2])
    have : 16 * c.n * 2 ^ (d.w - 1) ≤ 16 * 9 * 2 ^ 7 := Nat.mul_le_mul (by omega_using [h7]) this
    omega_using [this]

/-- The signed comb's shape: two rounds of `hamNc` combs of `w` teeth. -/
theorem hcombHLay {d : CombData} (hc : CfgOk c) (hw : 7 ≤ d.w ∧ d.w < 9) :
    HLay (c.hcombCfg d) size 2 (c.hamNc d.w) := by
  have h7 := hc.n10
  obtain ⟨hJ1, hJN⟩ := hamNc_bounds hc (w := d.w) (by omega_using [hw.1])
  obtain ⟨hN1, hN2⟩ := hamN_le hc (w := d.w) (by omega_using [hw.1])
  refine ⟨hcombLay hc ⟨by omega_using [hw.1], hw.2⟩, rfl,
    by show c.hamN d.w = d.w * 2 * c.hamNc d.w; rw [hamN_eq, Nat.mul_assoc],
    by show 2 ≤ d.w; omega_using [hw.1], by decide, by decide, hJ1, ?_, ?_⟩
  · have : 14 * c.hamNc d.w ≤ c.hamN d.w := by
      unfold Cfg.hamN; exact Nat.mul_le_mul_right _ (by omega_using [hw.1])
    omega_using [h7, this, hN2, hw.2]
  · refine Or.inr ?_
    show 16 * c.n * 2 ^ (d.w - 1) * 4194304 % 4294967296 = 0
    obtain ⟨u, hu⟩ : ∃ u, d.w - 1 = 6 + u := ⟨d.w - 7, by omega_using [hw.1]⟩
    rw [hu, Nat.pow_add, show 16 * c.n * (2 ^ 6 * 2 ^ u) * 4194304 = c.n * 2 ^ u * 4294967296 by
      rw [show (4294967296 : Nat) = 16 * 2 ^ 6 * 4194304 by decide]; ac_rfl]
    exact Nat.mul_mod_left _ _

/-! ## The comb's fixed facts, for `B` -/

/-- What the comb reads, after `Cfg.hPrep`: the comb's facts for `k`, with
`B`'s bits where the signed comb reads them. -/
theorem hFixed (hc : CfgOk c) {d : CombData} {base : Addr} {s₁ s₂ : State} {k B : Nat} {T : Addr}
    {ws : List (BitVec 64)} (hs : Scr s₁ base size c.dep)
    (hF : TCombFixed (c.combCfg d) c.C base size s₁ k T ws) (U : Unch base (hPrepW c) s₁.mem s₂.mem)
    (K : Keeps [.eax, .ebx, .ecx, .edx, .esi] s₁ s₂)
    (hB : ∀ t < c.hamN d.w, s₂.mem (off base (c.hamBits d.w + t)) = if B.testBit t then 1 else 0)
    (hBl : B < 2 ^ c.hamN d.w) :
    TCombFixed (c.hcombCfg d) c.C base size s₂ B T ws := by
  have h7 := hc.n10
  have hn := hs.nowrap
  have hsz : size = 8192 := rfl
  have e : ∀ i, i < 45 → wordsVal s₂.mem base (c.sl i) c.n = wordsVal s₁.mem base (c.sl i) c.n :=
    fun i hi => U.wordsVal (apart_hPrepW hc hi) (by have := sl_le c h7 (i := i) (by omega_using [hi]); omega_using [hn, this])
  have hW : ∀ w ∈ hPrepW c, w.1 + w.2 ≤ size := by
    have := wk_own c
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> (rw [hsz]; dsimp only)
    · omega_arith
    · rw [bitsAt_eq]; omega_using [h7]
  refine ⟨?_, fun y hy => ?_, ?_, hB, hBl, ?_, hF.tbl.of_unch (by rw [K.2.1, K.2.2]) U hW hF.out, hF.out,
    by rw [K.2.2, K.1 _ (by decide)]; exact hF.apart, by rw [K.1 _ (by decide)]; exact hF.sp_lo⟩
  · show toM c.C.p (2 ^ (64 * c.n)) (wordsVal s₂.mem base (c.sl AP) c.n) = _
    rw [e AP (by decide)]; exact hF.a
  · simp only [combRo, TCombCfg.toComb, Cfg.hcombCfg, Cfg.combCfg, Cfg.rcbSlots, List.mem_cons,
      List.not_mem_nil, or_false] at hy
    have h' := hF.ro_lt
    simp only [combRo, TCombCfg.toComb, Cfg.combCfg, Cfg.rcbSlots, List.mem_cons,
      List.not_mem_nil, or_false] at h'
    rcases hy with rfl | rfl | rfl
    · rw [show (c.hcombCfg d).M.n = c.n from rfl, e AP (by decide)]; exact h' _ (.inl rfl)
    · rw [show (c.hcombCfg d).M.n = c.n from rfl, e EM (by decide)]; exact h' _ (.inr (.inl rfl))
    · rw [show (c.hcombCfg d).M.n = c.n from rfl, e ZERO (by decide)]; exact h' _ (.inr (.inr rfl))
  · show wordsVal s₂.mem base (c.sl ZERO) c.n = 0
    rw [e ZERO (by decide)]; exact hF.zero
  · change (s₂.mem.readW (off base Cfg.combPtr) 32).setWidth 64 = T
    rw [unch_read32 U (by decide) (fun w hw => .inl (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · change 64 ≤ c.wk; rw [wk_eq]; omega_using [h7]
      · change 64 ≤ bitsAt c.n 3; rw [bitsAt_eq]; omega_using []))]
    exact hF.tsym

/-! ## The signed comb -/

/-- Hamburg's comb has room for `n`: `n ≤ 2^N`. -/
theorem hamN_n (hc : CfgOk c) {w : Nat} (hw : 1 ≤ w) (hsh : c.combShort = true → c.C.n < 2 ^ (8 * c.C.len)) :
    c.C.n ≤ 2 ^ c.hamN w := by
  cases hr : c.combShort
  · obtain ⟨h1, _⟩ := hamN_bounds c hw hr
    exact Nat.le_of_lt (Nat.lt_of_lt_of_le hc.n_lt (Nat.pow_le_pow_right (by decide) (by omega_using [h1])))
  · obtain ⟨h1, _⟩ := hamN_short c hw hr
    exact Nat.le_of_lt (Nat.lt_of_lt_of_le (hsh hr) (Nat.pow_le_pow_right (by decide) h1))

/-- What Hamburg's comb adds `c₀` to is congruent to `k`, and leaves `B` below
`2^N`: for any `k < 2^(64 n)`, and for short scalars `k < 2^(8 len)`, which is
below `2 n` where it takes `k mod n` first. -/
theorem hKv_ok (hc : CfgOk c) {w : Nat} (hw : 1 ≤ w) (hsh : c.combShort = true → c.C.n < 2 ^ (8 * c.C.len))
    (hr2 : c.combRed = true → 2 ^ (8 * c.C.len) ≤ 2 * c.C.n)
    (hnr : c.combShort = true → c.combRed = false → 8 * c.C.len < c.hamN w)
    {k : Nat} (hkl : k < 2 ^ (64 * c.n)) (hk : c.combShort = true → k < 2 ^ (8 * c.C.len)) :
    hKv c k % c.C.n = k % c.C.n ∧ hKv c k + c.hC0 (c.hamN w) < 2 ^ c.hamN w := by
  have hnN := hamN_n hc hw hsh
  have hn3 := hc.n_ge
  obtain ⟨hN1, _⟩ := hamN_le hc hw
  have hpow : 2 ^ c.hamN w = 2 * 2 ^ (c.hamN w - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega_using [hN1]
  have hC0 : 2 * c.hC0 (c.hamN w) + 1 + c.C.n ≤ 2 ^ c.hamN w := by
    have e : c.hC0 (c.hamN w) = (2 ^ c.hamN w - 1 - c.C.n) / 2 := rfl
    have ho := hc.n_odd
    rw [e]
    generalize 2 ^ c.hamN w = M at hnN hpow ⊢
    omega_using [hnN, hpow, ho]
  have hlow : ∀ {M : Nat}, k < 2 ^ M → M + 1 ≤ c.hamN w → k + c.hC0 (c.hamN w) < 2 ^ c.hamN w :=
    fun {M} hkM hM => by
      have hkN : k < 2 ^ (c.hamN w - 1) :=
        Nat.lt_of_lt_of_le hkM (Nat.pow_le_pow_right (by decide) (by omega_using [hM]))
      have := hC0_lt c (N := c.hamN w) hN1
      omega_using [hkN, this, hpow]
  unfold hKv
  cases hr : c.combRed
  · rw [ite_eq_right (by decide : ¬ (false = true))]
    refine ⟨rfl, ?_⟩
    cases hs : c.combShort
    · obtain ⟨h1, _⟩ := hamN_bounds c hw hs
      exact hlow hkl h1
    · exact hlow (hk hs) (hnr hs hr)
  · rw [ite_eq_left rfl]
    have hk2 : k < 2 * c.C.n := Nat.lt_of_lt_of_le (hk (combRed_short c hr)) (hr2 hr)
    by_cases h : c.C.n ≤ k
    · rw [ite_eq_left h]
      refine ⟨?_, by omega_using [hk2, hC0, h]⟩
      rw [Nat.mod_eq_of_lt (by omega_using [hk2, h]), Nat.mod_eq_sub_mod h,
        Nat.mod_eq_of_lt (by omega_using [hk2, h])]
    · rw [ite_eq_right h]
      exact ⟨rfl, by omega_using [hC0, h]⟩

/-- The four rounds' layout, from the two rounds': half as many combs. -/
theorem hLay4 {K : TCombCfg} {sz nc : Nat} (H : HLay K sz 2 nc) (hev : nc % 2 = 0) (h2 : 2 ≤ nc / 2) :
    HLay K sz 4 (nc / 2) := by
  obtain e : nc = 2 * (nc / 2) := by omega_using [hev]
  refine ⟨H.lay, by rw [H.J, e, Nat.mul_div_cancel_left _ (by decide)]; omega_arith,
    by rw [H.kbytes, e, Nat.mul_div_cancel_left _ (by decide), Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_assoc 2],
    H.w2, by decide, by decide, by omega_arith, by have := H.nc8; omega_arith, H.rowWrap⟩

/-- Hamburg's comb (`Cfg.hcomb`: `combC` for `hc4`, `combB` for `a = -3`,
else `combH`), from the bits of `B < 2^N`: `R = [k]G` for any `k` congruent to
a `k'` with `B = k' + c₀`. -/
theorem hcomb_ok (hc : CfgOk c) (hC : Law c.C) {d : CombData} (hw : 7 ≤ d.w ∧ d.w < 9)
    (hHF : HFacts c d) {base : Addr} {s : State} (hs : Scr s base size c.dep)
    (hM : ModOkW c.MP' size c.C.p s.mem base) {B : Nat} (hnN : c.C.n ≤ 2 ^ c.hamN d.w) {T : Addr}
    (hF : TCombFixed (c.hcombCfg d) c.C base size s B T (c.combWords d))
    (hb3 : sv c base s EM = c.mont (c.combForm.b3 c.C.b))
    (hsp : SpOk (c.hcomb d) (20 + c.dep)) :
    WP isa (c.hcomb d) s fun s' => KeepRegs (powClob) s s' ∧
      Unch base (combWx (c.hcombCfg d)) s.mem s'.mem ∧ ModOkW c.MP' size c.C.p s'.mem base ∧
      (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s'.mem base x c.n < c.C.p) ∧
      ∀ k k', k' % c.C.n = k % c.C.n → k' + c.hC0 (c.hamN d.w) < 2 ^ c.hamN d.w →
        B = k' + c.hC0 (c.hamN d.w) →
        Rep c.C (tmv c.C c.n base s' (c.sl RX)) (tmv c.C c.n base s' (c.sl RY))
          (tmv c.C c.n base s' (c.sl RZ)) (mul k (G c.C)) := by
  have hb : tmv c.C (c.hcombCfg d).M.n base s (c.hcombCfg d).S.b3 = Fin.ofNat c.C.p (c.combForm.b3 c.C.b) := by
    show toM c.C.p (2 ^ (64 * c.n)) (sv c base s EM) = _
    rw [hb3]; exact toM_cmont hc _
  have hVof : ∀ {P : Point c.C} {st nc : Nat} {tbl : List (List (Nat × Nat))}, HambOk c.C P nc d.w st tbl →
      HVals (c.hcombCfg d) c.C P st nc tbl := fun hP =>
    { hamb := hP
      unit := unitMod_pow_two hc.p_odd _
      one_lt := mont_lt hc 1
      one := by
        show toM c.C.p (2 ^ (64 * c.n)) (c.mont 1) = 1
        rw [toM_cmont hc]; rfl
      fn := hc.fp }
  have post : ∀ {P : Point c.C} {st nc : Nat} {tbl : List (List (Nat × Nat))}, HambOk c.C P nc d.w st tbl →
      nc * d.w * st = c.hamN d.w → ∀ {s' : State}, KeepRegs (powClob) s s' →
      Unch base (combWx (c.hcombCfg d)) s.mem s'.mem →
      ModOkW c.MP' size c.C.p s'.mem base →
      (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s'.mem base x c.n < c.C.p) →
      Rep c.C (tmv c.C c.n base s' (c.sl RX)) (tmv c.C c.n base s' (c.sl RY)) (tmv c.C c.n base s' (c.sl RZ))
        (zmul (hHi B (c.hcombCfg d).w st nc 0) P) →
      KeepRegs (powClob) s s' ∧
      Unch base (combWx (c.hcombCfg d)) s.mem s'.mem ∧ ModOkW c.MP' size c.C.p s'.mem base ∧
      (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s'.mem base x c.n < c.C.p) ∧
      ∀ k k', k' % c.C.n = k % c.C.n → k' + c.hC0 (c.hamN d.w) < 2 ^ c.hamN d.w →
        B = k' + c.hC0 (c.hamN d.w) →
        Rep c.C (tmv c.C c.n base s' (c.sl RX)) (tmv c.C c.n base s' (c.sl RY))
          (tmv c.C c.n base s' (c.sl RZ)) (mul k (G c.C)) := fun {P st nc tbl} hP hN {s'} K' U' M' L' R' => by
    refine ⟨K', U', M', L', fun k k' hkk hB eB => ?_⟩
    obtain ⟨hN1, _⟩ := hamN_le hc (w := d.w) (by omega_using [hw.1])
    have e := hamb_final_mod hC hP.onP hP.dbl hP.ord (k := k) (k' := k') (N := c.hamN d.w)
      (by unfold Cfg.hC0 at hB; exact hB) hnN hN1 hc.n_odd hkk
    rw [hHi_zero, show nc * (c.hcombCfg d).w * st = c.hamN d.w from hN, eB] at R'
    unfold Cfg.hC0 at R'
    rw [e] at R'
    exact R'
  unfold Cfg.hcomb at hsp ⊢
  by_cases h4 : c.hc4 = true
  · rw [ite_eq_left h4] at hsp ⊢
    rw [HFacts, ite_eq_left h4] at hHF
    obtain ⟨P, tbl, S, et, hP, hS4, hm, hS', hnc2, hev⟩ := hHF
    have hF' : TCombFixed (c.hcombCfg d) c.C base size s B T
        (VG.Impl.Weierstrass.tcombWords (c.hcombCfg d).M.n (2 ^ (64 * (c.hcombCfg d).M.n)) c.C.p (tbl ++ S)) := by
      rw [← et]; exact hF
    have hN : c.hamNc d.w / 2 * d.w * 4 = c.hamN d.w := by
      obtain e : c.hamNc d.w = 2 * (c.hamNc d.w / 2) := by omega_using [hev]
      rw [hamN_eq, e, Nat.mul_div_cancel_left _ (by decide)]
      rw [show d.w * (2 * (2 * (c.hamNc d.w / 2))) = c.hamNc d.w / 2 * d.w * 4 by
        rw [show (4 : Nat) = 2 * 2 from rfl]; ac_rfl]
    exact WP.mono (TCombC.combC_ok (hLay4 (hcombHLay hc hw) hev hnc2) hC (hVof hP) hc.p_lt hS' hnc2 hs hM hS4
      hF' (formOk_ofA c.C) hb hsp) fun s' ⟨K', U', M', L', R'⟩ => post hP hN K' U' M' L' R'
  · have h4' : c.hc4 = false := by simpa using h4
    rw [ite_eq_right h4] at hsp ⊢
    rw [HFacts, ite_eq_right h4] at hHF
    obtain ⟨⟨P, hP⟩, hS⟩ := hHF
    have hN : c.hamNc d.w * d.w * 2 = c.hamN d.w := by unfold Cfg.hamN; ac_rfl
    split
    · rename_i hm
      rw [hm] at hsp
      obtain ⟨hS', hnc2⟩ := hS hm
      exact WP.mono (TCombB.combB_ok (hcombHLay hc hw) hC (hVof hP) hc.p_lt hS' hnc2 hs hM hF (formOk_ofA c.C) hb
        (by rw [hm]; exact hsp)) fun s' ⟨K', U', M', L', R'⟩ => post hP hN K' U' M' L' R'
    · rename_i hm
      have hsp' : SpOk ((c.hcombCfg d).combH 2 (c.hamNc d.w) c.combForm) (20 + c.dep) := by
        revert hsp; split
        · rename_i h; exact absurd h (hm)
        · exact id
      exact WP.mono (combH_ok (hcombHLay hc hw) hC (hVof hP) hc.p_lt hs hM hF (formOk_ofA c.C) hb hsp')
        fun s' ⟨K', U', M', L', R'⟩ => post hP hN K' U' M' L' R'

end VG.Proof.Ecdsa.X86
