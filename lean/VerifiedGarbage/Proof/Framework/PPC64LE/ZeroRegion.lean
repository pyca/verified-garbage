module

public import VerifiedGarbage.Impl.Scrub.PPC64LE
public import VerifiedGarbage.TCB.PPC64LE.Isa
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
import VerifiedGarbage.Proof.Framework.Omega

/-!
# Zeroing a region of memory (PPC64LE)

`zeroRegion_run`: `Impl.Scrub.PPC64LE.zeroRegion n`, from `r12 = q` with `r0`
zero, zeroes the `n` bytes at `q`, within a writable region `⟨q, B⟩`, and
nothing else, changes no register but `r11` and `r12`, with a trace of the
addresses and the loops' branches alone. The clearing of
`scrubTail` zeroes its frames' regions with it
(`Proof/Framework/PPC64LE/Scrub.lean`), and `withStackScratchWiped` its buffer
(`Proof/Framework/PPC64LE/StackScratchWipe.lean`).
-/

@[expose] public section

open VG.Impl.Scrub.PPC64LE

namespace VG.PPC64LE.Scrub

/-- A byte `d < n` bytes above `a`, where `a` and its `n` bytes do not wrap
around, is at `a.toNat + d`. -/
theorem toNat_of_sub_lt {a x : Addr} {n : Nat} (hn : a.toNat + n ≤ 2 ^ 64) (h : (x - a).toNat < n) :
    x.toNat = a.toNat + (x - a).toNat := by
  have e : x = a + (x - a) := by bv_omega
  have he := congrArg BitVec.toNat e
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega_using [hn, h])] at he
  exact he

theorem toNat_sub_ofNat (p : Addr) (b : Nat) (h : b ≤ p.toNat) :
    (p - BitVec.ofNat 64 b).toNat = p.toNat - b := by
  have := p.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := b) (by omega_using [h]),
    show 2 ^ 64 - b + p.toNat = (p.toNat - b) + 2 ^ 64 by omega_using [h], Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega_using [])]

theorem toNat_add_ofNat (q : Addr) (o : Nat) (h : q.toNat + o < 2 ^ 64) :
    (q + BitVec.ofNat 64 o).toNat = q.toNat + o := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := o) (by omega_using [h]),
    Nat.mod_eq_of_lt h]

/-! ## The clearing's run -/

/-- `d` bytes above `a` is within `n` bytes of it, where `a` and its `n`
bytes do not wrap around, as natural numbers. -/
theorem sub_lt_iff {a x : Addr} {n : Nat} (hn : a.toNat + n ≤ 2 ^ 64) :
    (x - a).toNat < n ↔ a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + n := by
  constructor
  · intro h
    have := toNat_of_sub_lt hn h
    omega_using [this, h]
  · rintro ⟨h₁, h₂⟩
    rw [BitVec.toNat_sub]
    have := a.isLt
    rw [show 2 ^ 64 - a.toNat + x.toNat = (x.toNat - a.toNat) + 2 ^ 64 by omega_using [h₁, this],
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega_using [h₁, h₂, hn])]
    omega_using [h₁, h₂]

/-- `m` with the bytes at offsets `lo` to `hi - 1` from `q` zeroed. -/
def zeroOn (q : Addr) (lo hi : Nat) (m : Mem) : Mem :=
  fun x => if lo ≤ (x - q).toNat ∧ (x - q).toNat < hi then 0 else m x

theorem off_lt (x p : Addr) (o n : Nat) (ho : o + n < 2 ^ 64) :
    (x - (p + BitVec.ofNat 64 o)).toNat < n ↔ o ≤ (x - p).toNat ∧ (x - p).toNat < o + n := by
  have e : (x - (p + BitVec.ofNat 64 o)) + BitVec.ofNat 64 o = x - p := by bv_omega
  have e' := congrArg BitVec.toNat e
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := o) (by omega_using [ho])] at e'
  have h1 := (x - (p + BitVec.ofNat 64 o)).isLt
  have h2 := (x - p).isLt
  generalize (x - (p + BitVec.ofNat 64 o)).toNat = r at *
  generalize (x - p).toNat = d at *
  by_cases hc : r + o < 2 ^ 64
  · rw [Nat.mod_eq_of_lt hc] at e'; omega_using [e']
  · rw [show r + o = (r + o - 2 ^ 64) + 2 ^ 64 by omega_using [hc], Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega_using [ho, h1])] at e'
    omega_using [ho, h1, e', hc]

/-- The trace of `stores k n` from `r12 = q`. -/
def storesTr (q : Addr) : Nat → Nat → List Leak
  | _, 0 => []
  | k, n + 1 => .addr (q + BitVec.ofNat 64 (8 * k)) :: storesTr q (k + 1) n

/-- `stores k n` zeroes the doublewords at offsets `8k` to `8(k + n) - 1`
from `r12 = q + o`, within a writable region `⟨q, B⟩`. -/
theorem storesAt_run (q : Addr) (o B : Nat) (hB : B < 4096) (hqB : q.toNat + B ≤ 2 ^ 64) :
    ∀ (n k : Nat) (u : State), o + 8 * (k + n) ≤ B → u.gpr .r0 = 0 →
      u.gpr .r12 = q + BitVec.ofNat 64 o → ⟨q, B⟩ ∈ u.wr →
      execBlock isa (stores k n) u = some ({ u with
          mem := zeroOn (q + BitVec.ofNat 64 o) (8 * k) (8 * (k + n)) u.mem },
        storesTr (q + BitVec.ofNat 64 o) k n)
  | 0, k, u, _, _, _, _ => by
    simp only [stores, execBlock, storesTr]
    congr
    cases u; simp only [State.mk.injEq, and_true, true_and]
    funext x; simp only [zeroOn, Nat.add_zero]; split
    · next h => omega_using [h.1, h.2]
    · rfl
  | n + 1, k, u, hk, h0, h1, hw => by
    have hlt : q.toNat + (o + 8 * k) < 2 ^ 64 := by omega_using [hk, hqB]
    have hc : InRegions u.wr (u.gpr .r12 + BitVec.ofNat 64 (8 * k)) 8 := by
      refine ⟨_, hw, ?_⟩
      simp only [Region.Contains]
      rw [h1, show q + BitVec.ofNat 64 o + BitVec.ofNat 64 (8 * k) - q = BitVec.ofNat 64 (o + 8 * k) by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; bv_omega,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hlt])]
      omega_using [hk]
    simp only [stores, execBlock, exec_store_d (show Reg.r12 ≠ .r0 by decide)
      ⟨by omega_using [hk, hB], by omega_using []⟩ hc]
    rw [storesAt_run q o B hB hqB n (k + 1) { u with mem := u.mem.writeW (u.gpr .r12 + BitVec.ofNat 64 (8 * k)) (u.gpr .r0) }
      (by omega_using [hk]) h0 h1 hw]
    have hm : zeroOn (q + BitVec.ofNat 64 o) (8 * (k + 1)) (8 * (k + 1 + n))
        (u.mem.writeW (u.gpr .r12 + BitVec.ofNat 64 (8 * k)) (u.gpr .r0)) =
        zeroOn (q + BitVec.ofNat 64 o) (8 * k) (8 * (k + (n + 1))) u.mem := by
      funext x
      have e := off_lt x (q + BitVec.ofNat 64 o) (8 * k) 8 (by omega_using [hk, hB])
      simp only [zeroOn, Mem.writeW, Mem.write, h0, h1, Nat.reduceDiv, Nat.reduceMul]
      generalize (x - (q + BitVec.ofNat 64 o + BitVec.ofNat 64 (8 * k))).toNat = r at e ⊢
      generalize (x - (q + BitVec.ofNat 64 o)).toNat = d at e ⊢
      repeat' split
      all_goals first | (exfalso; omega) | rfl | (simp; done)
    simp only [Option.map_some, isa, addrs, h1, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, storesTr]
    rw [h1] at hm
    rw [hm]

/-! ### The `dcbz`s of `zeroRegion`

`dcbz r12, r0` zeroes the 128-byte block holding `r12`, at `r12` with its
low 7 bits cleared (`toNat_align`). From `r12 = q`, the blocks of
`zeroBlocks` start `blockOff q 1` bytes past `q` (between 1 and 128) and
follow each other (`blockOff_succ`), so together with the `std`s of the first
128 bytes and of those from the last `r12` on they zero the region and
nothing outside it (`zeroRegion_run`). -/

/-- Clearing the low 7 bits of a 64-bit number. -/
theorem nat_align (n : Nat) (hn : n < 2 ^ 64) : n &&& (2 ^ 57 - 1) * 2 ^ 7 = n / 2 ^ 7 * 2 ^ 7 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow,
    Nat.testBit_two_pow_sub_one]
  by_cases h7 : 7 ≤ i
  · by_cases h64 : i < 64
    · simp [h7, show i - 7 < 57 by omega, show i - 7 + 7 = i by omega]
    · have : n.testBit i = false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h7, show ¬ i - 7 < 57 by omega, show i - 7 + 7 = i by omega, this]
  · simp [h7]

/-- The address of the block `dcbz` zeroes. -/
theorem toNat_align (y : Addr) :
    (y &&& ~~~BitVec.ofNat 64 (dcbzBytes - 1)).toNat = y.toNat / 128 * 128 := by
  have hy := y.isLt
  rw [BitVec.toNat_and, BitVec.toNat_not]
  simp only [dcbzBytes, BitVec.toNat_ofNat]
  exact nat_align _ hy

/-- Each byte of zero is zero. -/
theorem extract_zero (w r : Nat) : BitVec.extractLsb' r 8 (0 : BitVec w) = 0 := by
  simp [BitVec.extractLsb']

/-- The offset from `q` of the block `dcbz` zeroes at `q + 128 j`. -/
def blockOff (q : Addr) (j : Nat) : Nat := (q.toNat + 128 * j) / 128 * 128 - q.toNat

/-- The blocks follow each other. -/
theorem blockOff_succ (q : Addr) (j : Nat) (hj : 1 ≤ j) : blockOff q j = blockOff q 1 + 128 * (j - 1) := by
  simp only [blockOff]; omega

/-- The first block starts within the first 128 bytes, past `q`. -/
theorem blockOff_one (q : Addr) : 1 ≤ blockOff q 1 ∧ blockOff q 1 ≤ 128 := by
  simp only [blockOff]; omega

/-- The block `dcbz` zeroes at `q + 128 j`, `j ≥ 1`, as an offset from `q`. -/
theorem dcbz_addr (q : Addr) (j : Nat) (hj : 1 ≤ j) (h : q.toNat + 128 * j < 2 ^ 64) :
    (q + BitVec.ofNat 64 (128 * j)) &&& ~~~BitVec.ofNat 64 (dcbzBytes - 1) =
      q + BitVec.ofNat 64 (blockOff q j) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_align, toNat_add_ofNat _ _ h, toNat_add_ofNat _ _ (by simp only [blockOff]; omega)]
  simp only [blockOff]; omega

/-- Of two writes of `r12`, the last is what is left. -/
theorem write_write12 (s : State) (a b : Addr) : (s.write .r12 a).write .r12 b = s.write .r12 b := by
  cases s; simp only [State.write, State.mk.injEq, and_true]
  funext r; split <;> rfl

/-- Writing `r12` with what it holds changes nothing. -/
theorem write_self12 (s : State) : s.write .r12 (s.gpr .r12) = s := by
  cases s; simp only [State.write, State.mk.injEq, and_true]
  funext r; split <;> simp_all

/-- The trace of `zeroBlocks k` from `r12 = q + 128 j`. -/
def zeroBlocksTr (q : Addr) (j : Nat) : Nat → List Leak
  | 0 => []
  | k + 1 => .addr (q + BitVec.ofNat 64 (128 * (j + 1))) :: zeroBlocksTr q (j + 1) k

/-- `zeroBlocks k` from `r12 = q + 128 j` zeroes its `k` blocks, within a
writable region `⟨q, n⟩` that ends past the last of them. -/
theorem zeroBlocks_run (q : Addr) (n : Nat) (hqn : q.toNat + n ≤ 2 ^ 64) (hn : n < 4096) :
    ∀ (k j : Nat) (u : State), 128 * (j + k) + 128 ≤ n → u.gpr .r0 = 0 →
      u.gpr .r12 = q + BitVec.ofNat 64 (128 * j) → ⟨q, n⟩ ∈ u.wr →
      execBlock isa (zeroBlocks k) u = some ({ u.write .r12 (q + BitVec.ofNat 64 (128 * (j + k))) with
          mem := zeroOn q (blockOff q 1 + 128 * j) (blockOff q 1 + 128 * (j + k)) u.mem },
        zeroBlocksTr q j k)
  | 0, j, u, _, _, h12, _ => by
    simp only [zeroBlocks, execBlock, zeroBlocksTr, Nat.add_zero, ← h12, write_self12]
    congr
    cases u; simp only [State.mk.injEq, and_true, true_and]
    funext x; simp only [zeroOn]; split
    · next h => omega
    · rfl
  | k + 1, j, u, hk, h0, h12, hw => by
    have hb := blockOff_one q
    have hbo := blockOff_succ q (j + 1) (by omega)
    have hlt : q.toNat + 128 * (j + 1) < 2 ^ 64 := by omega
    -- after `addi`
    have ha : exec (.addi .r12 .r12 128) u = some (u.write .r12 (q + BitVec.ofNat 64 (128 * (j + 1)))) := by
      rw [exec_addi (by decide) (by decide), h12]
      congr 2
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
    generalize hu₁ : u.write .r12 (q + BitVec.ofNat 64 (128 * (j + 1))) = u₁ at ha
    have hu₁12 : u₁.gpr .r12 = q + BitVec.ofNat 64 (128 * (j + 1)) := by rw [← hu₁]; exact RegUpd.gpr_write_self ..
    have hu₁0 : u₁.gpr .r0 = 0 := by rw [← hu₁, RegUpd.gpr_write_of_ne _ _ (by decide)]; exact h0
    have hu₁wr : u₁.wr = u.wr := by rw [← hu₁]; rfl
    have hu₁m : u₁.mem = u.mem := by rw [← hu₁]; rfl
    have hea : u₁.gpr .r12 + u₁.gpr .r0 = q + BitVec.ofNat 64 (128 * (j + 1)) := by
      rw [hu₁12, hu₁0]; exact BitVec.add_zero _
    have hal := dcbz_addr q (j + 1) (by omega) hlt
    have hin : InRegions u₁.wr (q + BitVec.ofNat 64 (blockOff q (j + 1))) dcbzBytes := by
      refine ⟨_, hu₁wr ▸ hw, ?_⟩
      simp only [Region.Contains, dcbzBytes]
      rw [show q + BitVec.ofNat 64 (blockOff q (j + 1)) - q = BitVec.ofNat 64 (blockOff q (j + 1)) by bv_omega,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    have hd : exec (.dcbz .r12 .r0) u₁ =
        some { u₁ with mem := u₁.mem.write (q + BitVec.ofNat 64 (blockOff q (j + 1))) dcbzBytes 0 } := by
      simp only [exec, addrX, show Reg.r12 ≠ .r0 by decide, ne_eq, not_false_eq_true, ite_true,
        Option.bind_some, hea, hal, State.store, hin]
    have ih := zeroBlocks_run q n hqn hn k (j + 1)
      { u₁ with mem := u₁.mem.write (q + BitVec.ofNat 64 (blockOff q (j + 1))) dcbzBytes 0 }
      (by omega) hu₁0 hu₁12 (hu₁wr ▸ hw)
    simp only [zeroBlocks, execBlock, isa] at ha hd ih ⊢
    simp only [ha, hd, ih, Option.map_some]
    have hm : zeroOn q (blockOff q 1 + 128 * (j + 1)) (blockOff q 1 + 128 * (j + 1 + k))
        (u₁.mem.write (q + BitVec.ofNat 64 (blockOff q (j + 1))) dcbzBytes 0) =
        zeroOn q (blockOff q 1 + 128 * j) (blockOff q 1 + 128 * (j + (k + 1))) u.mem := by
      rw [hu₁m]
      funext x
      have e := off_lt x q (blockOff q (j + 1)) dcbzBytes (by simp only [dcbzBytes]; omega)
      simp only [zeroOn, Mem.write]
      generalize (x - (q + BitVec.ofNat 64 (blockOff q (j + 1)))).toNat = r at e ⊢
      generalize (x - q).toNat = d at e ⊢
      have hdz : dcbzBytes = 128 := rfl
      by_cases h1 : r < dcbzBytes <;>
        by_cases h2 : blockOff q 1 + 128 * (j + 1) ≤ d ∧ d < blockOff q 1 + 128 * (j + 1 + k) <;>
        by_cases h3 : blockOff q 1 + 128 * j ≤ d ∧ d < blockOff q 1 + 128 * (j + (k + 1)) <;>
        simp only [h1, h2, h3, ite_true, ite_false] <;>
        first | (exfalso; omega) | simp only [extract_zero, and_self, ite_true]
    rw [hm, show j + 1 + k = j + (k + 1) by omega]
    simp only [zeroBlocksTr, addrs, hea, List.map_cons, List.map_nil, List.nil_append, List.cons_append]
    rw [← hu₁]
    cases u
    simp only [State.write, Option.some.injEq, Prod.mk.injEq, State.mk.injEq, and_true]
    funext r; split <;> rfl


/-! ### Composing the zeroed ranges -/

/-- Zeroing offsets `a` to `b' - 1`, then `b` to `c - 1`, where the two
ranges meet or overlap. -/
theorem zeroOn_over (q : Addr) (a b b' c : Nat) (m : Mem) (hab : a ≤ b) (hbb : b ≤ b') (hbc : b' ≤ c) :
    zeroOn q b c (zeroOn q a b' m) = zeroOn q a c m := by
  funext x
  simp only [zeroOn]
  generalize (x - q).toNat = y
  repeat' split
  all_goals first | rfl | (exfalso; omega)

/-- Zeroing `c` bytes from `q + d` is zeroing offsets `d` to `d + c - 1` from `q`. -/
theorem zeroOn_shift (q : Addr) (d c : Nat) (m : Mem) (h : d + c < 2 ^ 64) :
    zeroOn (q + BitVec.ofNat 64 d) 0 c m = zeroOn q d (d + c) m := by
  funext x
  have e := off_lt x q d c h
  simp only [zeroOn, Nat.zero_le, true_and]
  generalize (x - (q + BitVec.ofNat 64 d)).toNat = r at e ⊢
  generalize (x - q).toNat = y at e ⊢
  repeat' split
  all_goals first | rfl | (exfalso; omega)

/-! ### The loops, counted down in `r11` -/

/-- The trace of `m` rounds of a loop from round `i`, the rounds' traces `T`. -/
def loopTr (T : Nat → List Leak) (i : Nat) : Nat → List Leak
  | 0 => []
  | 1 => T i ++ [.branch false]
  | m + 2 => T i ++ .branch true :: loopTr T (i + 1) (m + 1)

theorem eval_r11 (s : State) : isa.eval (.nonzero .d .r11) s = some (s.gpr .r11 != 0) := by
  rw [show isa.eval (.nonzero .d .r11) s = some ((s.gpr .r11).setWidth 64 != 0) from rfl, BitVec.setWidth_eq]

/-- A loop whose round `i < K`, from `r12 = R i`, zeroes offsets `lo + st i`
to `lo + st (i + 1) - 1` from `q` within the writable region `⟨q, B⟩`, moves
`r12` to `R (i + 1)` and counts `r11` down: `m` rounds of it from round `i`
and `r11 = m` zero the offsets of those rounds and leave `r11` zero. -/
theorem loop_gen (body : List Instr) (q : Addr) (B : Nat) (R : Nat → Addr) (lo st : Nat)
    (T : Nat → List Leak) (K : Nat)
    (hpass : ∀ i < K, ∀ u : State, u.gpr .r0 = 0 → u.gpr .r12 = R i → ⟨q, B⟩ ∈ u.wr →
      ∃ g : Reg → BitVec 64, execBlock isa (body ++ [.subi .r11 .r11 1]) u =
          some ({ u with gpr := g, mem := zeroOn q (lo + st * i) (lo + st * (i + 1)) u.mem }, T i) ∧
        g .r12 = R (i + 1) ∧ g .r11 = u.gpr .r11 - 1 ∧ ∀ r, r ≠ .r11 → r ≠ .r12 → g r = u.gpr r) :
    ∀ (m i : Nat) (u : State), 0 < m → i + m ≤ K → K < 2 ^ 15 → u.gpr .r0 = 0 → u.gpr .r12 = R i →
      ⟨q, B⟩ ∈ u.wr → u.gpr .r11 = BitVec.ofNat 64 m →
      ∃ g : Reg → BitVec 64, Exec isa (.loop (.block (body ++ [.subi .r11 .r11 1])) (.nonzero .d .r11)) u
          (loopTr T i m) { u with gpr := g, mem := zeroOn q (lo + st * i) (lo + st * (i + m)) u.mem } ∧
        g .r12 = R (i + m) ∧ g .r11 = 0 ∧ ∀ r, r ≠ .r11 → r ≠ .r12 → g r = u.gpr r
  | 0, _, _, h, _, _, _, _, _, _ => absurd h (Nat.lt_irrefl 0)
  | 1, i, u, _, hi, _, h0, h12, hw, h11 => by
    obtain ⟨g, he, g12, g11, gr⟩ := hpass i (by omega_using [hi]) u h0 h12 hw
    have hz : g .r11 = 0 := by rw [g11, h11]; decide
    refine ⟨g, Exec.loopExit (Exec.block he) ?_, g12, hz, gr⟩
    rw [eval_r11]
    show some (g .r11 != 0) = some false
    rw [hz]; decide
  | m + 2, i, u, _, hi, hK, h0, h12, hw, h11 => by
    obtain ⟨g, he, g12, g11, gr⟩ := hpass i (by omega_using [hi]) u h0 h12 hw
    have hm : g .r11 = BitVec.ofNat 64 (m + 1) := by
      rw [g11, h11, show m + 2 = (m + 1) + 1 from rfl, BitVec.ofNat_add, show BitVec.ofNat 64 1 = 1 from rfl,
        BitVec.add_sub_cancel]
    obtain ⟨g', hl, g12', g11', gr'⟩ := loop_gen body q B R lo st T K hpass (m + 1) (i + 1)
      { u with gpr := g, mem := zeroOn q (lo + st * i) (lo + st * (i + 1)) u.mem } (by omega_using [])
      (by omega_using [hi]) hK (by rw [← h0]; exact gr .r0 (by decide) (by decide)) g12 hw hm
    have hne : isa.eval (.nonzero .d .r11)
        { u with gpr := g, mem := zeroOn q (lo + st * i) (lo + st * (i + 1)) u.mem } = some true := by
      rw [eval_r11]
      show some (g .r11 != 0) = some true
      rw [hm]
      simp only [Option.some.injEq, bne_iff_ne, ne_eq]
      intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat] at this
      change (m + 1) % 2 ^ 64 = 0 at this
      rw [Nat.mod_eq_of_lt (by omega_using [hi, hK])] at this
      omega_using [this]
    have e := Exec.loopNext (Exec.block he) hne hl
    rw [show i + 1 + (m + 1) = i + (m + 2) by omega_using []] at e g12'
    rw [zeroOn_over q (lo + st * i) (lo + st * (i + 1)) (lo + st * (i + 1)) (lo + st * (i + (m + 2))) u.mem
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega_using [])) _) (Nat.le_refl _)
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega_using [])) _)] at e
    exact ⟨g', e, g12', g11', fun r h₁ h₂ => (gr' r h₁ h₂).trans (gr r h₁ h₂)⟩

/-- `ctrLoop k body`, of `k` rounds as `loop_gen` asks, from `r12 = R 0`. -/
theorem ctrLoop_run (body : List Instr) (q : Addr) (B : Nat) (R : Nat → Addr) (lo st : Nat)
    (T : Nat → List Leak) (k : Nat)
    (hpass : ∀ i < k, ∀ u : State, u.gpr .r0 = 0 → u.gpr .r12 = R i → ⟨q, B⟩ ∈ u.wr →
      ∃ g : Reg → BitVec 64, execBlock isa (body ++ [.subi .r11 .r11 1]) u =
          some ({ u with gpr := g, mem := zeroOn q (lo + st * i) (lo + st * (i + 1)) u.mem }, T i) ∧
        g .r12 = R (i + 1) ∧ g .r11 = u.gpr .r11 - 1 ∧ ∀ r, r ≠ .r11 → r ≠ .r12 → g r = u.gpr r)
    (hk0 : 0 < k) (hk : k < 2 ^ 15) (u : State) (h0 : u.gpr .r0 = 0) (h12 : u.gpr .r12 = R 0)
    (hw : ⟨q, B⟩ ∈ u.wr) :
    ∃ g : Reg → BitVec 64, Exec isa (ctrLoop k body) u ([] ++ loopTr T 0 k)
        { u with gpr := g, mem := zeroOn q lo (lo + st * k) u.mem } ∧
      g .r12 = R k ∧ ∀ r, r ≠ .r11 → r ≠ .r12 → g r = u.gpr r := by
  have hli : execBlock isa [.li .r11 k] u = some (u.write .r11 (BitVec.ofNat 64 k), []) := by
    simp only [execBlock, isa, exec_li hk, Option.map_some, addrs, List.map_nil, List.append_nil]
  obtain ⟨g, hl, g12, -, gr⟩ := loop_gen body q B R lo st T k hpass k 0 (u.write .r11 (BitVec.ofNat 64 k))
    hk0 (by omega_using []) hk (by rw [RegUpd.gpr_write_of_ne _ _ (by decide)]; exact h0)
    (by rw [RegUpd.gpr_write_of_ne _ _ (by decide)]; exact h12) (by rw [RegUpd.wr_write]; exact hw)
    (RegUpd.gpr_write_self ..)
  rw [Nat.mul_zero, Nat.add_zero, Nat.zero_add] at hl
  rw [Nat.zero_add] at g12
  exact ⟨g, Exec.seq (.block hli) hl, g12, fun r h₁ h₂ => (gr r h₁ h₂).trans (RegUpd.gpr_write_of_ne _ _ h₁)⟩

/-! ### `zeroWords` -/

/-- A round of `zeroWords`'s loop from `r12 = q + o`: 8 `std`s, then `r12`
moved past them. -/
theorem pass_run (q : Addr) (B o : Nat) (hB : B < 4096) (hqB : q.toNat + B ≤ 2 ^ 64) (ho : o + 64 ≤ B)
    (u : State) (h0 : u.gpr .r0 = 0) (h12 : u.gpr .r12 = q + BitVec.ofNat 64 o) (hw : ⟨q, B⟩ ∈ u.wr) :
    ∃ g : Reg → BitVec 64, execBlock isa ((stores 0 8 ++ [.addi .r12 .r12 64]) ++ [.subi .r11 .r11 1]) u =
        some ({ u with gpr := g, mem := zeroOn q o (o + 64) u.mem }, storesTr (q + BitVec.ofNat 64 o) 0 8) ∧
      g .r12 = q + BitVec.ofNat 64 (o + 64) ∧ g .r11 = u.gpr .r11 - 1 ∧
      ∀ r, r ≠ .r11 → r ≠ .r12 → g r = u.gpr r := by
  have hs := storesAt_run q o B hB hqB 8 0 u (by omega_using [ho]) h0 h12 hw
  rw [show 8 * 0 = 0 from rfl, show 8 * (0 + 8) = 64 from rfl,
    zeroOn_shift q o 64 u.mem (by omega_using [ho, hB])] at hs
  refine ⟨((({ u with mem := zeroOn q o (o + 64) u.mem } : State).write .r12
      (q + BitVec.ofNat 64 (o + 64))).write .r11 (u.gpr .r11 - 1)).gpr, ?_,
    by rw [RegUpd.gpr_write_of_ne _ _ (by decide), RegUpd.gpr_write_self],
    by rw [RegUpd.gpr_write_self], fun r h₁ h₂ => ?_⟩
  · rw [execBlock_append, execBlock_append, hs, Option.bind_some]
    simp only [execBlock, isa, exec_addi (show Reg.r12 ≠ .r0 by decide) (show 64 < 2 ^ 15 by decide),
      exec_subi (show Reg.r11 ≠ .r0 by decide) (show 1 ≤ 2 ^ 15 by decide), Option.map_some, Option.bind_some,
      addrs, List.map_nil, List.append_nil, RegUpd.gpr_write_of_ne _ _ (show Reg.r11 ≠ .r12 by decide)]
    rw [h12, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    rfl
  · rw [RegUpd.gpr_write_of_ne _ _ h₁, RegUpd.gpr_write_of_ne _ _ h₂]

/-- Where `zeroWords w` leaves `r12`, as an offset, from `r12 = q + o`. -/
def wordsEnd (o w : Nat) : Nat := if w < 16 then o else o + 64 * (w / 8)

/-- The trace of `zeroWords w` from `r12 = q + o`. -/
def wordsTr (q : Addr) (o w : Nat) : List Leak :=
  if w < 16 then storesTr (q + BitVec.ofNat 64 o) 0 w
  else ([] ++ loopTr (fun i => storesTr (q + BitVec.ofNat 64 (o + 64 * i)) 0 8) 0 (w / 8)) ++
    storesTr (q + BitVec.ofNat 64 (o + 64 * (w / 8))) 0 (w % 8)

/-- `zeroWords w` from `r12 = q + o` zeroes offsets `o` to `o + 8 w - 1`
from `q`, within the writable region `⟨q, B⟩`, and changes no register but
`r11` and `r12`. -/
theorem zeroWords_run (q : Addr) (B o w : Nat) (hB : B < 4096) (hqB : q.toNat + B ≤ 2 ^ 64)
    (how : o + 8 * w ≤ B) (u : State) (h0 : u.gpr .r0 = 0) (h12 : u.gpr .r12 = q + BitVec.ofNat 64 o)
    (hw : ⟨q, B⟩ ∈ u.wr) :
    ∃ g : Reg → BitVec 64, Exec isa (zeroWords w) u (wordsTr q o w)
        { u with gpr := g, mem := zeroOn q o (o + 8 * w) u.mem } ∧
      g .r12 = q + BitVec.ofNat 64 (wordsEnd o w) ∧ ∀ r, r ≠ .r11 → r ≠ .r12 → g r = u.gpr r := by
  unfold zeroWords wordsTr wordsEnd
  by_cases hw16 : w < 16
  · simp only [hw16, ↓reduceIte]
    have hs := storesAt_run q o B hB hqB w 0 u (by omega_using [how]) h0 h12 hw
    rw [show 8 * 0 = 0 from rfl, Nat.zero_add, zeroOn_shift q o _ u.mem (by omega_using [how, hB])] at hs
    exact ⟨u.gpr, .block hs, h12, fun _ _ _ => rfl⟩
  · simp only [hw16, ↓reduceIte]
    obtain ⟨g, hl, g12, gr⟩ := ctrLoop_run (stores 0 8 ++ [.addi .r12 .r12 64]) q B
      (fun i => q + BitVec.ofNat 64 (o + 64 * i)) o 64
      (fun i => storesTr (q + BitVec.ofNat 64 (o + 64 * i)) 0 8) (w / 8)
      (fun i hi v v0 v12 vw => by
        obtain ⟨g, he, g12, g11, gr⟩ := pass_run q B (o + 64 * i) hB hqB
          (by omega_using [hi, how]) v v0 v12 vw
        refine ⟨g, ?_, by rw [g12, Nat.mul_add, Nat.mul_one, Nat.add_assoc], g11, gr⟩
        rw [he, Nat.mul_add, Nat.mul_one, Nat.add_assoc])
      (by omega_using [hw16]) (by omega_using [how, hB]) u h0 (by rw [Nat.mul_zero, Nat.add_zero]; exact h12) hw
    have hs := storesAt_run q (o + 64 * (w / 8)) B hB hqB (w % 8) 0
      { u with gpr := g, mem := zeroOn q o (o + 64 * (w / 8)) u.mem } (by omega_using [how])
      ((gr .r0 (by decide) (by decide)).trans h0) g12 hw
    rw [show 8 * 0 = 0 from rfl, Nat.zero_add, zeroOn_shift q _ _ _ (by omega_using [how, hB]),
      zeroOn_over q o (o + 64 * (w / 8)) (o + 64 * (w / 8)) _ u.mem (by omega_using []) (Nat.le_refl _)
        (by omega_using []),
      show o + 64 * (w / 8) + 8 * (w % 8) = o + 8 * w by omega_using []] at hs
    exact ⟨g, Exec.seq hl (.block hs), g12, gr⟩

/-! ### `zeroRegion` -/

/-- `dcbz r12, r0` from `r12 = q + 128 j`, `j ≥ 1`, zeroes the block of
`zeroBlocks`'s `j`-th `dcbz`, within the writable region `⟨q, B⟩` that ends
past it. -/
theorem dcbz_run (q : Addr) (B j : Nat) (hj : 1 ≤ j) (hB : B < 4096) (hqB : q.toNat + B ≤ 2 ^ 64) (hjB : 128 * j + 128 ≤ B)
    (u : State) (h0 : u.gpr .r0 = 0) (h12 : u.gpr .r12 = q + BitVec.ofNat 64 (128 * j)) (hw : ⟨q, B⟩ ∈ u.wr) :
    execBlock isa [.dcbz .r12 .r0] u =
      some ({ u with mem := zeroOn q (blockOff q 1 + 128 * (j - 1)) (blockOff q 1 + 128 * j) u.mem },
        [.addr (q + BitVec.ofNat 64 (128 * j))]) := by
  have hb := blockOff_one q
  have hbo := blockOff_succ q j hj
  have hlt : q.toNat + 128 * j < 2 ^ 64 := by omega
  have hea : u.gpr .r12 + u.gpr .r0 = q + BitVec.ofNat 64 (128 * j) := by
    rw [h12, h0]; exact BitVec.add_zero _
  have hal := dcbz_addr q j hj hlt
  have hin : InRegions u.wr (q + BitVec.ofNat 64 (blockOff q j)) dcbzBytes := by
    refine ⟨_, hw, ?_⟩
    simp only [Region.Contains, dcbzBytes]
    rw [show q + BitVec.ofNat 64 (blockOff q j) - q = BitVec.ofNat 64 (blockOff q j) by bv_omega,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hd : exec (.dcbz .r12 .r0) u =
      some { u with mem := u.mem.write (q + BitVec.ofNat 64 (blockOff q j)) dcbzBytes 0 } := by
    simp only [exec, addrX, show Reg.r12 ≠ .r0 by decide, ne_eq, not_false_eq_true, ite_true,
      Option.bind_some, hea, hal, State.store, hin]
  have hm : u.mem.write (q + BitVec.ofNat 64 (blockOff q j)) dcbzBytes 0 =
      zeroOn q (blockOff q 1 + 128 * (j - 1)) (blockOff q 1 + 128 * j) u.mem := by
    funext x
    have e := off_lt x q (blockOff q j) dcbzBytes (by simp only [dcbzBytes]; omega)
    simp only [zeroOn, Mem.write]
    generalize (x - (q + BitVec.ofNat 64 (blockOff q j))).toNat = r at e ⊢
    generalize (x - q).toNat = d at e ⊢
    have hdz : dcbzBytes = 128 := rfl
    by_cases h1 : r < dcbzBytes <;>
      by_cases h2 : blockOff q 1 + 128 * (j - 1) ≤ d ∧ d < blockOff q 1 + 128 * j <;>
      simp only [h1, h2, ite_true, ite_false] <;>
      first | (exfalso; omega) | simp only [extract_zero, and_self, ite_true]
  simp only [execBlock, isa] at hd ⊢
  simp only [hd, Option.map_some, addrs, hea, List.map_cons, List.map_nil, List.append_nil, hm]

/-- The trace of `zeroMid k` from `r12 = q + 128`. -/
def midTr (q : Addr) (k : Nat) : List Leak :=
  if k < 4 then zeroBlocksTr q 1 k else [] ++ loopTr (fun i => zeroBlocksTr q (1 + i) 1) 0 k

/-- `zeroMid k` from `r12 = q + 128` zeroes `zeroBlocks`'s blocks `2` to
`k + 1`, within the writable region `⟨q, B⟩` that ends past them. -/
theorem zeroMid_run (q : Addr) (B k : Nat) (hB : B < 4096) (hqB : q.toNat + B ≤ 2 ^ 64)
    (hkB : 128 * (1 + k) + 128 ≤ B) (u : State) (h0 : u.gpr .r0 = 0)
    (h12 : u.gpr .r12 = q + BitVec.ofNat 64 (128 * 1)) (hw : ⟨q, B⟩ ∈ u.wr) :
    ∃ g : Reg → BitVec 64, Exec isa (zeroMid k) u (midTr q k)
        { u with gpr := g, mem := zeroOn q (blockOff q 1 + 128 * 1) (blockOff q 1 + 128 * (1 + k)) u.mem } ∧
      g .r12 = q + BitVec.ofNat 64 (128 * (1 + k)) ∧ ∀ r, r ≠ .r11 → r ≠ .r12 → g r = u.gpr r := by
  unfold zeroMid midTr
  by_cases hk4 : k < 4
  · simp only [hk4, ↓reduceIte]
    have he := zeroBlocks_run q B hqB hB k 1 u hkB h0 h12 hw
    exact ⟨(u.write .r12 (q + BitVec.ofNat 64 (128 * (1 + k)))).gpr, .block he, RegUpd.gpr_write_self ..,
      fun r _ h₂ => RegUpd.gpr_write_of_ne _ _ h₂⟩
  · simp only [hk4, ↓reduceIte]
    obtain ⟨g, hl, g12, gr⟩ := ctrLoop_run (zeroBlocks 1) q B (fun i => q + BitVec.ofNat 64 (128 * (1 + i)))
      (blockOff q 1 + 128 * 1) 128 (fun i => zeroBlocksTr q (1 + i) 1) k
      (fun i hi v v0 v12 vw => by
        have he := zeroBlocks_run q B hqB hB 1 (1 + i) v (by omega_using [hi, hkB]) v0 v12 vw
        refine ⟨((v.write .r12 (q + BitVec.ofNat 64 (128 * (1 + i + 1)))).write .r11
            ((v.write .r12 (q + BitVec.ofNat 64 (128 * (1 + i + 1)))).gpr .r11 - 1)).gpr, ?_,
          by rw [RegUpd.gpr_write_of_ne _ _ (by decide), RegUpd.gpr_write_self, Nat.add_assoc],
          by rw [RegUpd.gpr_write_self, RegUpd.gpr_write_of_ne _ _ (by decide)],
          fun r h₁ h₂ => by rw [RegUpd.gpr_write_of_ne _ _ h₁, RegUpd.gpr_write_of_ne _ _ h₂]⟩
        rw [execBlock_append, he, Option.bind_some]
        simp only [execBlock, isa, exec_subi (show Reg.r11 ≠ .r0 by decide) (show 1 ≤ 2 ^ 15 by decide),
          Option.map_some, addrs, List.map_nil, List.append_nil]
        rw [show blockOff q 1 + 128 * (1 + i) = blockOff q 1 + 128 * 1 + 128 * i by omega_using [],
          show blockOff q 1 + 128 * (1 + i + 1) = blockOff q 1 + 128 * 1 + 128 * (i + 1) by omega_using []]
        rfl)
      (by omega_using [hk4]) (by omega_using [hkB, hB]) u h0 (by rw [Nat.add_zero]; exact h12) hw
    refine ⟨g, ?_, g12, gr⟩
    rw [show blockOff q 1 + 128 * (1 + k) = blockOff q 1 + 128 * 1 + 128 * k by omega_using []]
    exact hl

/-- The trace of `zeroRegion n` from `r12 = q`. -/
def zeroTr (q : Addr) (n : Nat) : List Leak :=
  if n < 512 then wordsTr q 0 (n / 8)
  else wordsTr q 0 16 ++ ([.addr (q + BitVec.ofNat 64 (128 * 1))] ++
    (midTr q ((n - 128) / 128 - 1) ++ wordsTr q (128 * ((n - 128) / 128)) ((n - 128 * ((n - 128) / 128)) / 8)))

/-- `zeroRegion n` zeroes the first `n` bytes of the writable region `⟨q, B⟩`
at `r12 = q`, and changes no register but `r11` and `r12`. -/
theorem zeroRegion_runIn (q : Addr) (n B : Nat) (hnB : n ≤ B) (hB : B < 4096) (h8 : n % 8 = 0)
    (hqB : q.toNat + B ≤ 2 ^ 64)
    (u : State) (h0 : u.gpr .r0 = 0) (h12 : u.gpr .r12 = q) (hw : ⟨q, B⟩ ∈ u.wr) :
    ∃ g : Reg → BitVec 64, Exec isa (zeroRegion n) u (zeroTr q n) { u with gpr := g, mem := zeroOn q 0 n u.mem } ∧
      ∀ r, r ≠ .r11 → r ≠ .r12 → g r = u.gpr r := by
  have hq0 : q + BitVec.ofNat 64 0 = q := BitVec.add_zero q
  have h12' : u.gpr .r12 = q + BitVec.ofNat 64 0 := by rw [hq0]; exact h12
  unfold zeroRegion zeroTr
  by_cases hs : n < 512
  · simp only [hs, ↓reduceIte]
    obtain ⟨g, he, -, gr⟩ := zeroWords_run q B 0 (n / 8) hB hqB (by omega) u h0 h12' hw
    rw [show 0 + 8 * (n / 8) = n by omega] at he
    exact ⟨g, he, gr⟩
  · simp only [hs, ↓reduceIte]
    generalize hK : (n - 128) / 128 = K
    have hK1 : 128 * K + 128 ≤ n := by omega
    have hK2 : n - 128 * K < 256 := by omega
    have hK3 : 3 ≤ K := by omega
    have hb := blockOff_one q
    obtain ⟨g₁, e₁, g₁12, g₁r⟩ := zeroWords_run q B 0 16 hB hqB (by omega) u h0 h12' hw
    generalize hu₁ : ({ u with gpr := g₁, mem := zeroOn q 0 (0 + 8 * 16) u.mem } : State) = u₁ at e₁
    have u₁0 : u₁.gpr .r0 = 0 := by rw [← hu₁]; exact (g₁r .r0 (by decide) (by decide)).trans h0
    have u₁12 : u₁.gpr .r12 = q + BitVec.ofNat 64 (128 * 1) := by rw [← hu₁]; exact g₁12
    have u₁w : u₁.wr = u.wr := by rw [← hu₁]
    have e₂ := dcbz_run q B 1 (Nat.le_refl 1) hB hqB (by omega) u₁ u₁0 u₁12 (u₁w ▸ hw)
    generalize hu₂ : ({ u₁ with mem := zeroOn q (blockOff q 1 + 128 * (1 - 1)) (blockOff q 1 + 128 * 1) u₁.mem } : State) = u₂ at e₂
    obtain ⟨g₃, e₃, g₃12, g₃r⟩ := zeroMid_run q B (K - 1) hB hqB (by omega) u₂
      (by rw [← hu₂]; exact u₁0) (by rw [← hu₂]; exact u₁12) (by rw [← hu₂, u₁w]; exact hw)
    generalize hu₃ : ({ u₂ with gpr := g₃, mem := zeroOn q (blockOff q 1 + 128 * 1) (blockOff q 1 + 128 * (1 + (K - 1))) u₂.mem } : State) = u₃ at e₃
    obtain ⟨g₄, e₄, -, g₄r⟩ := zeroWords_run q B (128 * K) ((n - 128 * K) / 8) hB hqB (by omega) u₃
      (by rw [← hu₃]; show g₃ .r0 = 0; rw [g₃r .r0 (by decide) (by decide), ← hu₂]; exact u₁0)
      (by rw [← hu₃]; show g₃ .r12 = _; rw [g₃12, show 1 + (K - 1) = K by omega])
      (by rw [← hu₃, ← hu₂, u₁w]; exact hw)
    have e := Exec.seq e₁ (Exec.seq (Exec.block e₂) (Exec.seq e₃ e₄))
    refine ⟨g₄, ?_, fun r h₁ h₂ => ?_⟩
    · subst hu₃ hu₂ hu₁
      rw [zeroOn_over q 0 (blockOff q 1 + 128 * (1 - 1)) (0 + 8 * 16) (blockOff q 1 + 128 * 1) u.mem
          (by omega) (by omega) (by omega),
        zeroOn_over q 0 (blockOff q 1 + 128 * 1) (blockOff q 1 + 128 * 1) (blockOff q 1 + 128 * (1 + (K - 1)))
          u.mem (by omega) (Nat.le_refl _) (by omega),
        zeroOn_over q 0 (128 * K) (blockOff q 1 + 128 * (1 + (K - 1))) (128 * K + 8 * ((n - 128 * K) / 8))
          u.mem (by omega) (by omega) (by omega),
        show 128 * K + 8 * ((n - 128 * K) / 8) = n by omega] at e
      exact e
    · rw [g₄r r h₁ h₂, ← hu₃]; show g₃ r = _; rw [g₃r r h₁ h₂, ← hu₂]; show u₁.gpr r = _
      rw [← hu₁]; exact g₁r r h₁ h₂

/-- `zeroRegion n` zeroes the `n` bytes of the writable region at `r12 = q`. -/
theorem zeroRegion_run (q : Addr) (n : Nat) (hn : n < 4096) (h8 : n % 8 = 0) (hqn : q.toNat + n ≤ 2 ^ 64)
    (u : State) (h0 : u.gpr .r0 = 0) (h12 : u.gpr .r12 = q) (hw : ⟨q, n⟩ ∈ u.wr) :
    ∃ g : Reg → BitVec 64, Exec isa (zeroRegion n) u (zeroTr q n) { u with gpr := g, mem := zeroOn q 0 n u.mem } ∧
      ∀ r, r ≠ .r11 → r ≠ .r12 → g r = u.gpr r :=
  zeroRegion_runIn q n n (Nat.le_refl n) hn h8 hqn u h0 h12 hw

end VG.PPC64LE.Scrub
