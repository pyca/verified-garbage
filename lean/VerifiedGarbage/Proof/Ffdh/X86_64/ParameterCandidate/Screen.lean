module

public import Aesop.BuiltinRules
public import VerifiedGarbage.Impl.Ffdh.X86_64.ParameterCandidate.Residue
public import VerifiedGarbage.Proof.Bignum.X86_64.Mont
public import VerifiedGarbage.Proof.Ffdh.X86_64.ParameterCandidate.Data
public import VerifiedGarbage.Proof.Ffdh.X86_64.ParameterCandidate.Memory
public import VerifiedGarbage.Proof.Ffdh.X86_64.ParameterCandidate.PhaseData
public import VerifiedGarbage.Proof.RsaKeyGen.X86_64.ModE
public import VerifiedGarbage.Spec.Ffdh
import VerifiedGarbage.Proof.Bignum.X86_64.Loop
import VerifiedGarbage.Proof.Bignum.X86_64.Row
import VerifiedGarbage.Proof.Ffdh.ParameterCandidate.Shape
import VerifiedGarbage.Proof.Ffdh.ParameterCandidate.Sieve
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MillerRabin.X86_64.CallerStages
import VerifiedGarbage.Proof.RsaKeyGen.Table

/-! # FFDH parameter candidates on x86-64: exact small remainders -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.ParameterCandidate

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Impl.Ffdh.X86_64.ParameterCandidate VG.Proof.RsaKeyGen.X86_64
open VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64

/-- An addition whose carry is added back: congruent modulo 2^64 − 1. -/
theorem endAround_bv (a b : BitVec 64) :
    (a + b + BitVec.signExtend 64 (0 : BitVec 32) +
      (BitVec.ofBool (decide (2 ^ 64 ≤ a.toNat + b.toNat))).setWidth 64).toNat % (2 ^ 64 - 1) =
      (a.toNat + b.toNat) % (2 ^ 64 - 1) := by
  have ha := a.isLt
  have hb := b.isLt
  rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 from by decide, BitVec.add_zero]
  by_cases h : 2 ^ 64 ≤ a.toNat + b.toNat
  · simp only [h, decide_true, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofBool,
      Bool.toNat_true]
    omega_using [h]
  · simp only [h, decide_false, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofBool,
      Bool.toNat_false]
    omega_using [h]

/-- One word of `fold`: word `w − 1 − j` into RSI, modulo 2^64 − 1. -/
theorem foldWord_ok {s : State} {B : Addr} {Z d w j : Nat} (hs : Scr s B Z) (h8 : s.gpr .r8 = off B d)
    (h12 : s.gpr .r12 = BitVec.ofNat 64 w) (h14 : s.gpr .r14 = BitVec.ofNat 64 j) (hj : j < w)
    (hd : d + 8 * w ≤ Z) :
    WP isa (.block foldWord) s fun t =>
      (t.gpr .rsi).toNat % (2 ^ 64 - 1) =
        ((s.gpr .rsi).toNat + (word s.mem B (d + 8 * (w - 1 - j))).toNat) % (2 ^ 64 - 1) ∧
      t.mem = s.mem ∧ Keep [.rax, .rsi] s t := by
  have hn := hs.nowrap
  have hix : s.gpr .r12 - 1 - s.gpr .r14 = BitVec.ofNat 64 (w - 1 - j) := by
    rw [h12, h14]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have : (1 : BitVec 64).toNat = 1 := rfl
    rw [this]; omega_arith
  refine WP.mono (WP.keep [.rax, .rsi] (Q := fun t =>
    (t.gpr .rsi).toNat % (2 ^ 64 - 1) =
        ((s.gpr .rsi).toNat + (word s.mem B (d + 8 * (w - 1 - j))).toNat) % (2 ^ 64 - 1) ∧
      t.mem = s.mem) ?_ rfl) fun t ⟨⟨h, hm⟩, k⟩ => ⟨h, hm, k⟩
  unfold foldWord
  xrun [State.ea, ix, addr0 h8 hix, hs.ld (show d + 8 * (w - 1 - j) + 8 ≤ Z by omega_arith), sx_ofNat]
  exact endAround_bv _ _

/-- After `j` words of `fold`. -/
structure FoldInv (s₀ : State) (B : Addr) (d w : Nat) (j : Nat) (t : State) : Prop where
  val : (t.gpr .rsi).toNat % (2 ^ 64 - 1) = hiw s₀.mem B d w (w - j) % (2 ^ 64 - 1)
  mem : t.mem = s₀.mem
  r8 : t.gpr .r8 = s₀.gpr .r8
  r12 : t.gpr .r12 = s₀.gpr .r12
  r14 : t.gpr .r14 = BitVec.ofNat 64 j
  keep : Keep [.rax, .rsi, .r14] s₀ t

/-- The words of the number at `d` into RSI = 0, modulo 2^64 − 1. -/
theorem foldWords_ok {s : State} {B : Addr} {Z d w : Nat} (hs : Scr s B Z) (h8 : s.gpr .r8 = off B d)
    (h12 : s.gpr .r12 = BitVec.ofNat 64 w) (h14 : s.gpr .r14 = BitVec.ofNat 64 0) (hw : 1 ≤ w)
    (hw' : w < 2 ^ 31) (hd : d + 8 * w ≤ Z) (hsi : s.gpr .rsi = 0) :
    WP isa (.loop (.seq (.block foldWord) (.block [.alu .add .r14 (.imm 1), .alu .cmp .r14 (.reg .r12)])) .ne)
      s fun t => (t.gpr .rsi).toNat % (2 ^ 64 - 1) = wv s.mem B d w % (2 ^ 64 - 1) ∧ t.mem = s.mem ∧
        Keep [.rax, .rsi, .r14] s t := by
  refine wp_upto (a := 0) (N := w) (by omega_using [hw]) (FoldInv s B d w) ?_
    (fun t hI => ⟨?_, hI.mem, hI.keep⟩)
    ⟨by rw [hsi, Nat.sub_zero]; unfold hiw; rw [Nat.sub_self]; simp [wv], rfl, rfl, rfl, h14,
      Keep.refl _ _⟩
  · intro j _ hj t hI
    refine WP.seq (WP.mono (foldWord_ok (hs.congr hI.keep.2.2) (hI.r8.trans h8) (hI.r12.trans h12)
      hI.r14 hj hd) fun t₁ ⟨h1, hm₁, k₁⟩ => ?_)
    refine WP.mono (count_ok t₁ ((k₁.gpr (by decide)).trans hI.r14)
      ((k₁.gpr (by decide)).trans (hI.r12.trans h12)) (by omega_using [hw', hj]) (by omega_using [hw']))
      fun t' ⟨hz, h14', hm', k'⟩ => ⟨hz, ⟨?_, by rw [hm', hm₁, hI.mem],
        (k'.gpr (by decide)).trans ((k₁.gpr (by decide)).trans hI.r8),
        (k'.gpr (by decide)).trans ((k₁.gpr (by decide)).trans hI.r12), h14',
        ((hI.keep.trans k₁).trans k').mono (by decide)⟩⟩
    rw [k'.gpr (by decide), h1, hI.mem, Nat.add_mod, hI.val, ← Nat.add_mod,
      hiw_step s.mem B d w (w - (j + 1)) (by omega_using [hj]),
      show w - (j + 1) + 1 = w - j by omega_using [hj], show w - 1 - j = w - (j + 1) by omega_using []]
    generalize hiw s.mem B d w (w - j) = H
    generalize (word s.mem B (d + 8 * (w - (j + 1)))).toNat = W
    omega_using []
  · rw [hI.val, Nat.sub_self]; unfold hiw; simp only [Nat.mul_zero, Nat.add_zero, Nat.sub_zero]

/-! ## Membership of a small remainder -/

theorem memberStep_ok {s : State} {r v : Nat} {acc : Bool} (hr : r < 2 ^ 31) (hv : v < 2 ^ 31)
    (hsi : s.gpr .rsi = BitVec.ofNat 64 r) (hcx : s.gpr .rcx = 1)
    (hax : s.gpr .rax = if acc then 1 else 0) :
    WP isa (.block (memberStep v)) s fun t =>
      (t.gpr .rax = if (acc || decide (r = v)) then 1 else 0) ∧ t.gpr .rsi = s.gpr .rsi ∧
        t.gpr .rcx = s.gpr .rcx ∧ t.mem = s.mem ∧ Keep [.rsi, .rax] s t := by
  refine WP.mono (WP.keep [.rsi, .rax] (Q := fun t =>
    (t.gpr .rax = if (acc || decide (r = v)) then 1 else 0) ∧ t.gpr .rsi = s.gpr .rsi ∧
      t.gpr .rcx = s.gpr .rcx ∧ t.mem = s.mem) ?_ rfl)
    fun t ⟨⟨ha, hs, hc, hm⟩, k⟩ => ⟨ha, hs, hc, hm, k.mono (by decide)⟩
  have hz := ofNat_sub_beq (j := r) (N := v) (by omega_arith) (by omega_arith)
  unfold memberStep
  by_cases h : r = v
  · xrun [hsi, hcx, hax, sx_ofNat hv, hz, h, execCmov, eval]
    cases acc <;> simp
  · xrun [hsi, hcx, hax, sx_ofNat hv, hz, h, execCmov, eval]
    cases acc <;> simp

theorem memberSteps_ok {r : Nat} (hr : r < 2 ^ 31) :
    ∀ (vals : List Nat) (_ : ∀ v ∈ vals, v < 2 ^ 31) {acc : Bool} {s : State}
      (_ : s.gpr .rsi = BitVec.ofNat 64 r) (_ : s.gpr .rcx = 1) (_ : s.gpr .rax = if acc then 1 else 0),
      WP isa (.block (vals.flatMap memberStep)) s fun t =>
        (t.gpr .rax = if (acc || decide (r ∈ vals)) then 1 else 0) ∧ t.gpr .rsi = s.gpr .rsi ∧
          t.gpr .rcx = s.gpr .rcx ∧ t.mem = s.mem ∧ Keep [.rsi, .rax] s t
  | [], _, acc, s, _, _, hax => WP.block_nil ⟨by simpa using hax, rfl, rfl, rfl, Keep.refl _ _⟩
  | v :: vs, hvals, acc, s, hsi, hcx, hax => by
    rw [List.flatMap_cons]
    refine WP.block_append (WP.mono (memberStep_ok hr (hvals v (by simp)) hsi hcx hax)
      fun u ⟨hu, hus, huc, hum, k⟩ => ?_)
    refine WP.mono (memberSteps_ok hr vs (fun w hw => hvals w (by simp [hw])) (hus.trans hsi)
      (huc.trans hcx) hu) fun t ⟨ht, hts, htc, htm, k'⟩ => ?_
    refine ⟨?_, hts.trans hus, htc.trans huc, htm.trans hum, (k.trans k').mono (by decide)⟩
    rw [ht]
    by_cases h1 : r = v <;> by_cases h2 : r ∈ vs <;> cases acc <;> simp [h1, h2]

/-- `memberFlag vals`: RAX is 1 if the remainder in RSI is one of `vals`, else 0. -/
theorem memberFlag_ok {s : State} {r : Nat} {vals : List Nat} (hr : r < 2 ^ 31)
    (hvals : ∀ v ∈ vals, v < 2 ^ 31) (hsi : s.gpr .rsi = BitVec.ofNat 64 r) :
    WP isa (.block (memberFlag vals)) s fun t =>
      (t.gpr .rax = if decide (r ∈ vals) then 1 else 0) ∧ t.mem = s.mem ∧ Keep [.rsi, .rax, .rcx] s t := by
  unfold memberFlag
  refine WP.block_append ?_
  refine WP.mono (WP.keep [.rax, .rcx] (Q := fun u => u.gpr .rax = (if false then 1 else 0) ∧
    u.gpr .rcx = 1 ∧ u.gpr .rsi = s.gpr .rsi ∧ u.mem = s.mem) (by xrun) rfl)
    fun u ⟨⟨hua, huc, hus, hum⟩, k⟩ => ?_
  refine WP.mono (memberSteps_ok hr vals hvals (hus.trans hsi) huc hua)
    fun v ⟨hva, _, _, hvm, k'⟩ => ⟨by simpa only [Bool.false_or] using hva, hvm.trans hum,
      (k.trans k').mono (by decide)⟩

private theorem and_mask (x : BitVec 64) (k : Nat) (hk : k < 31) :
    (x &&& BitVec.signExtend 64 (BitVec.ofNat 32 (2 ^ k - 1))).toNat = x.toNat % 2 ^ k := by
  have h1 : 2 ^ k - 1 < 2 ^ 31 := by
    have := Nat.pow_lt_pow_right (a := 2) (by decide) hk; omega
  rw [sx_ofNat h1, BitVec.toNat_and, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have : (2 : Nat) ^ 31 < 2 ^ 64 := by decide
                         omega_using [h1]),
    Nat.and_two_pow_sub_one_eq_mod]

/-- `lowCheck (2 ^ k - 1)`: ZF is whether RAX is 1 and the low word at R8 is 3
modulo `2 ^ k`. -/
theorem lowCheck_ok {s : State} {b : Bool} (k : Nat) (hk : 2 ≤ k) (hk' : k < 31)
    (hrd : InRegions (s.rd ++ s.wr) (s.gpr .r8) 8) (hax : s.gpr .rax = if b then 1 else 0) :
    WP isa (.block (lowCheck (2 ^ k - 1))) s fun t =>
      t.zf = some (b && decide ((s.mem.readW (s.gpr .r8) 64).toNat % 2 ^ k = 3)) ∧ t.mem = s.mem ∧
        Keep [.rax, .rcx, .rdx] s t := by
  refine WP.mono (WP.keep [.rax, .rcx, .rdx] (Q := fun t =>
    t.zf = some (b && decide ((s.mem.readW (s.gpr .r8) 64).toNat % 2 ^ k = 3)) ∧ t.mem = s.mem) ?_ rfl)
    fun t ⟨⟨hz, hm⟩, kk⟩ => ⟨hz, hm, kk⟩
  have h4 : 4 ≤ 2 ^ k := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) hk; simpa using this
  have hlow : ((s.mem.readW (s.gpr .r8) 64 &&& BitVec.signExtend 64 (BitVec.ofNat 32 (2 ^ k - 1))) -
      (3 : BitVec 64) == 0) = decide ((s.mem.readW (s.gpr .r8) 64).toNat % 2 ^ k = 3) := by
    rw [sub_beq_zero]
    by_cases h : (s.mem.readW (s.gpr .r8) 64).toNat % 2 ^ k = 3
    · simp only [h, decide_true, beq_iff_eq]
      apply BitVec.eq_of_toNat_eq; rw [and_mask _ _ hk', h]; rfl
    · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
      intro he; apply h; rw [← and_mask _ _ hk', he]; rfl
  unfold lowCheck
  cases b <;> by_cases h : (s.mem.readW (s.gpr .r8) 64).toNat % 2 ^ k = 3 <;>
    xrun [State.ea, at0, hrd, hax, sx_ofNat (show 3 < 2 ^ 31 by decide), hlow, h, execCmov, eval,
      BitVec.add_zero, show BitVec.ofInt 64 0 = 0#64 from rfl, Bool.not_true, Bool.not_false]

/-- One `foldStep k`: RSI := RSI mod 2^k + RSI / 2^k. -/
theorem foldStep_ok (k : Nat) (hk : k = 8 ∨ k = 16 ∨ k = 32) (s : State) :
    WP isa (.block (foldStep k)) s fun t =>
      (t.gpr .rsi).toNat = (s.gpr .rsi).toNat % 2 ^ k + (s.gpr .rsi).toNat / 2 ^ k ∧ t.mem = s.mem ∧
        Keep [.rdx, .rsi] s t := by
  refine WP.mono (WP.keep [.rdx, .rsi] (Q := fun t =>
    (t.gpr .rsi).toNat = (s.gpr .rsi).toNat % 2 ^ k + (s.gpr .rsi).toNat / 2 ^ k ∧ t.mem = s.mem) ?_ rfl)
    fun t ⟨⟨h, hm⟩, kk⟩ => ⟨h, hm, kk⟩
  have hx := (s.gpr .rsi).isLt
  unfold foldStep
  rcases hk with rfl | rfl | rfl <;> xrun <;>
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow] <;> omega_using []

/-- `reduce255`: RSI := RSI mod 255. -/
theorem reduce255_ok (s : State) :
    WP isa (.block reduce255) s fun t => (t.gpr .rsi).toNat = (s.gpr .rsi).toNat % 255 ∧ t.mem = s.mem ∧
      Keep [.rdx, .rsi] s t := by
  have hx := (s.gpr .rsi).isLt
  unfold reduce255
  refine WP.block_append (WP.block_append (WP.block_append (WP.block_append
    (WP.mono (foldStep_ok 32 (by decide) s) fun u₁ ⟨h₁, m₁, k₁⟩ => ?_) ) ) )
  refine WP.mono (foldStep_ok 16 (by decide) u₁) fun u₂ ⟨h₂, m₂, k₂⟩ => ?_
  refine WP.mono (foldStep_ok 8 (by decide) u₂) fun u₃ ⟨h₃, m₃, k₃⟩ => ?_
  refine WP.mono (foldStep_ok 8 (by decide) u₃) fun u₄ ⟨h₄, m₄, k₄⟩ => ?_
  have hv : (u₄.gpr .rsi).toNat % 255 = (s.gpr .rsi).toNat % 255 ∧ (u₄.gpr .rsi).toNat < 264 := by
    rw [h₄, h₃, h₂, h₁]
    generalize (s.gpr .rsi).toNat = x at hx ⊢
    omega_using [hx]
  refine WP.mono (WP.keep [.rdx, .rsi] (Q := fun t =>
    (t.gpr .rsi).toNat = (s.gpr .rsi).toNat % 255 ∧ t.mem = u₄.mem) ?_ rfl)
    fun t ⟨⟨h, hm⟩, kk⟩ => ⟨h, hm.trans (m₄.trans (m₃.trans (m₂.trans m₁))),
      ((((k₁.trans k₂).trans k₃).trans k₄).trans kk).mono (by decide)⟩
  obtain ⟨hmod, hlt⟩ := hv
  have h255 : BitVec.signExtend 64 (255 : BitVec 32) = BitVec.ofNat 64 255 := by decide
  have hy := (u₄.gpr .rsi).isLt
  have hc : (BitVec.ofNat 64 255).toNat = 255 := rfl
  generalize hu : u₄.gpr .rsi = y at hmod hlt hy
  by_cases h : y.toNat < 255
  · have hd : decide (y.toNat < (BitVec.ofNat 64 255).toNat) = true := by rw [hc]; exact decide_eq_true h
    xrun [hu, h255, execCmov, eval, hd]
    omega_using [hmod, h]
  · have hd : decide (y.toNat < (BitVec.ofNat 64 255).toNat) = false := by rw [hc]; exact decide_eq_false h
    xrun [hu, h255, execCmov, eval, hd]
    rw [BitVec.toNat_sub, hc]
    omega_using [hmod, hlt, h]

/-- The candidate in aN, its words folded modulo 2^64 − 1, in RSI; R8 is
aN's base. -/
theorem fold_ok {s : State} {B : Addr} {Z w : Nat} {minv : BitVec 64}
    (hg : Good s B Z w minv) (hZ : slot w 8 ≤ Z) (hw : 1 ≤ w) (hw' : w < 2 ^ 31) :
    WP isa fold s fun t =>
      (t.gpr .rsi).toNat % (2 ^ 64 - 1) = wv s.mem B (slot w aN) w % (2 ^ 64 - 1) ∧
        t.gpr .r8 = off B (slot w aN) ∧ t.mem = s.mem ∧ Keep [.r12, .r8, .rsi, .r14, .rax] s t := by
  have hl : ∀ i < 32, InRegions (s.rd ++ s.wr) (off B (8 * i)) 8 := fun i hi =>
    hg.scr.ld (by have := hdr_lt_slot w 8 hi; omega_arith)
  unfold fold
  refine WP.seq (WP.mono (WP.keep [.r12, .r8, .rsi, .r14]
    (Q := fun t => t.gpr .r12 = BitVec.ofNat 64 w ∧
      t.gpr .r8 = off B (slot w aN) ∧ t.gpr .rsi = 0 ∧ t.gpr .r14 = BitVec.ofNat 64 0 ∧ t.mem = s.mem)
    (by xrun [State.ea, hdr, hg.rdi, hdrOff, hl sW (by decide), hl (sArr aN) (by decide), hg.hdr.hw,
      hg.hdr.harr aN (by decide)]) rfl) fun u ⟨⟨h12, h8, hsi, h14, hm⟩, k⟩ => ?_)
  refine WP.mono (foldWords_ok (hg.scr.congr k.2.2) h8 h12 h14 hw hw'
    (by have := slot_le (w := w) (show aN < 8 by decide); omega_arith) hsi)
    fun v ⟨hv, hvm, kv⟩ => ⟨by rw [hv, hm], by rw [kv.gpr (by decide), h8], hvm.trans hm,
      (k.trans kv).mono (by decide)⟩

/-! ## The generators' congruences, with the small primes of p and q -/

/-- What the generator check accepts: p ≡ 3 mod 8 and `allowed2` modulo 255,
or p ≡ 3 mod 4 and `allowed5` modulo 255. -/
def screen (generator p : Nat) : Bool :=
  if generator = 2 then decide (p % 8 = 3) && decide (p % 255 ∈ allowed2)
  else decide (p % 4 = 3) && decide (p % 255 ∈ allowed5)

theorem allowed2_lt : ∀ v ∈ allowed2, v < 2 ^ 31 := by decide +kernel
theorem allowed5_lt : ∀ v ∈ allowed5, v < 2 ^ 31 := by decide +kernel

private theorem low_mod {m : Mem} {p : Addr} {d n k : Nat} (hn : 1 ≤ n) (hk : k ≤ 64) :
    (m.readW (off p d) 64).toNat % 2 ^ k = wv m p d n % 2 ^ k := by
  obtain ⟨n, rfl⟩ : ∃ n', n = 1 + n' := ⟨n - 1, by omega_using [hn]⟩
  rw [wv_add]
  simp only [wv, Nat.mul_zero, Nat.pow_zero, Nat.one_mul, Nat.zero_add, Nat.add_zero, Nat.mul_one]
  have hd : 2 ^ k ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hk
  obtain ⟨c, hc⟩ := hd
  rw [hc, Nat.mul_assoc, Nat.add_mul_mod_self_left]

theorem generatorCode_ok {s : State} {B : Addr} {Z w : Nat} {minv : BitVec 64} {vals : List Nat} {k : Nat}
    (hg : Good s B Z w minv) (hZ : slot w 8 ≤ Z) (hw : 1 ≤ w) (hw' : w < 2 ^ 31)
    (hvals : ∀ v ∈ vals, v < 2 ^ 31) (hk : 2 ≤ k) (hk' : k < 31) :
    WP isa (.seq fold (.block (reduce255 ++ memberFlag vals ++ lowCheck (2 ^ k - 1)))) s fun t =>
      t.zf = some (decide (wv s.mem B (slot w aN) w % 255 ∈ vals) &&
        decide (wv s.mem B (slot w aN) w % 2 ^ k = 3)) ∧
      t.mem = s.mem ∧ Keep [.rbx, .r12, .r8, .rsi, .r14, .rax, .rcx, .rdx, .rbp, .r13] s t := by
  refine WP.seq (WP.mono (fold_ok hg hZ hw hw') fun u₀ ⟨hv₀, h8₀, hm₀, k₀⟩ => ?_)
  refine WP.block_append (WP.block_append (WP.mono (reduce255_ok u₀) fun u ⟨hv', hm', k'⟩ => ?_))
  have hv : (u.gpr .rsi).toNat = wv s.mem B (slot w aN) w % 255 := by
    rw [hv', ← Nat.mod_mod_of_dvd _ (show 255 ∣ 2 ^ 64 - 1 by decide), hv₀,
      Nat.mod_mod_of_dvd _ (show 255 ∣ 2 ^ 64 - 1 by decide)]
  have h8 : u.gpr .r8 = off B (slot w aN) := (k'.gpr (by decide)).trans h8₀
  have hm : u.mem = s.mem := hm'.trans hm₀
  have k₁ : Keep [.rbx, .r12, .r8, .rsi, .r14, .rax, .rcx, .rdx, .rbp, .r13] s u :=
    (k₀.trans k').mono (by decide)
  have hsi : u.gpr .rsi = BitVec.ofNat 64 (wv s.mem B (slot w aN) w % 255) := by
    rw [← hv, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine WP.mono (memberFlag_ok (by omega_arith) hvals hsi) fun v ⟨hva, hvm, kv⟩ => ?_
  have hrd : InRegions (v.rd ++ v.wr) (v.gpr .r8) 8 := by
    rw [kv.gpr (by decide), h8, kv.2.1, kv.2.2, k₁.2.1, k₁.2.2]
    exact hg.scr.ld (by have := slot_le (w := w) (show aN < 8 by decide); omega_arith)
  refine WP.mono (lowCheck_ok k hk hk' hrd hva) fun t ⟨hz, htm, kt⟩ =>
    ⟨?_, htm.trans (hvm.trans hm), ((k₁.trans kv).trans kt).mono (by decide)⟩
  rw [hz, kv.gpr (by decide), h8, hvm, hm, low_mod hw (by omega_using [hk'])]

private theorem allowed2_shape : ∀ r < 255, r ∈ allowed2 → r % 3 = 2 := by decide +kernel
private theorem allowed5_shape : ∀ r < 255, r ∈ allowed5 → r % 5 = 2 ∨ r % 5 = 3 := by decide +kernel

/-- The accepted remainders have the generator's congruence. -/
theorem screen_shape {bits generator p : Nat} (hb1 : 512 ≤ bits) (hb2 : bits ≤ 8192)
    (hbits : Spec.RsaKeyGen.bitLength p = bits) (hgen : generator = 2 ∨ generator = 5) :
    (Spec.Ffdh.generationShape bits generator p && screen generator p) = screen generator p := by
  rcases hgen with rfl | rfl
  · by_cases h : p % 8 = 3 ∧ p % 255 ∈ allowed2
    · have h3 := allowed2_shape _ (Nat.mod_lt _ (by decide)) h.2
      have : p % 24 = 11 := by have := Nat.mod_mod_of_dvd p (show 3 ∣ 255 by decide); omega
      simp [Spec.Ffdh.generationShape, screen, hb1, hb2, hbits, h.1, h.2, this]
    · have : screen 2 p = false := by
        simp only [screen, ite_true, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        by_cases h1 : p % 8 = 3
        · exact Or.inr fun h2 => h ⟨h1, h2⟩
        · exact Or.inl h1
      rw [this, Bool.and_false]
  · by_cases h : p % 4 = 3 ∧ p % 255 ∈ allowed5
    · have h5 := allowed5_shape _ (Nat.mod_lt _ (by decide)) h.2
      have : p % 10 = 3 ∨ p % 10 = 7 := by have := Nat.mod_mod_of_dvd p (show 5 ∣ 255 by decide); omega
      simp [Spec.Ffdh.generationShape, screen, hb1, hb2, hbits, h.1, h.2, this]
    · have : screen 5 p = false := by
        simp only [screen, show (5 : Nat) ≠ 2 from by decide, ite_false, Bool.and_eq_false_iff,
          decide_eq_false_iff_not]
        by_cases h1 : p % 4 = 3
        · exact Or.inr fun h2 => h ⟨h1, h2⟩
        · exact Or.inl h1
      rw [this, Bool.and_false]

/-- The public generator selector implements `screen`, after the candidate's exact-width proof. -/
theorem generatorCheck_ok {s : State} {B : Addr} {Z w bits generator : Nat} {minv : BitVec 64}
    (hg : Good s B Z w minv) (hZ : slot w 8 ≤ Z) (hw : 1 ≤ w) (hw' : w < 2 ^ 31)
    (hb1 : 512 ≤ bits) (hb2 : bits ≤ 8192)
    (hbits : Spec.RsaKeyGen.bitLength (wv s.mem B (slot w aN) w) = bits)
    (hgen : generator = 2 ∨ generator = 5) (hreg : s.gpr .rdx = BitVec.ofNat 64 generator) :
    WP isa generatorCheck s fun t => t.zf = some (Spec.Ffdh.generationShape bits generator
        (wv s.mem B (slot w aN) w) && screen generator (wv s.mem B (slot w aN) w)) ∧
      t.mem = s.mem ∧ Keep [.rbx, .r12, .r8, .rsi, .r14, .rax, .rcx, .rdx, .rbp, .r13] s t := by
  rw [screen_shape hb1 hb2 hbits hgen]
  rcases hgen with rfl | rfl
  · unfold generatorCheck
    refine WP.seq (WP.mono (WP.keep [.rdx] (Q := fun u => u.zf = some true ∧ u.mem = s.mem)
      (by xrun [hreg]) rfl) fun u ⟨⟨hz, hm⟩, k⟩ => ?_)
    have hgu : Good u B Z w minv := ⟨hg.scr.congr k.2.2, (k.gpr (by decide)).trans hg.rdi,
      by rw [hm]; exact hg.hdr⟩
    refine WP.ite true (by simp [eval, hz]) ?_ (fun h => by simp at h)
    intro _
    exact WP.mono (generatorCode_ok (k := 3) hgu hZ hw hw' allowed2_lt (by decide) (by decide))
      fun t ⟨hz', hm', k'⟩ =>
      ⟨by rw [hz', hm]; simp only [screen, ite_true, Bool.and_comm, show (2 : Nat) ^ 3 = 8 from rfl], hm'.trans hm,
        (k.trans k').mono (by decide)⟩
  · unfold generatorCheck
    refine WP.seq (WP.mono (WP.keep [.rdx] (Q := fun u => u.zf = some false ∧ u.mem = s.mem)
      (by xrun [hreg]) rfl) fun u ⟨⟨hz, hm⟩, k⟩ => ?_)
    have hgu : Good u B Z w minv := ⟨hg.scr.congr k.2.2, (k.gpr (by decide)).trans hg.rdi,
      by rw [hm]; exact hg.hdr⟩
    refine WP.ite false (by simp [eval, hz]) (fun h => by simp at h) ?_
    intro _
    exact WP.mono (generatorCode_ok (k := 2) hgu hZ hw hw' allowed5_lt (by decide) (by decide))
      fun t ⟨hz', hm', k'⟩ =>
      ⟨by rw [hz', hm]; simp only [screen, show (5 : Nat) ≠ 2 from by decide, ite_false, Bool.and_comm,
          show (2 : Nat) ^ 2 = 4 from rfl],
        hm'.trans hm, (k.trans k').mono (by decide)⟩

end VG.Proof.Ffdh.X86_64.ParameterCandidate

end

/-! ### `Ffdh.X86_64.ParameterCandidate.CheckGenerator`, which the modules that import this one used -/

section

/-! ### `Ffdh.X86_64.ParameterCandidate.Consume`, which the modules that import this one used -/

section

/-! # FFDH parameter generation on x86-64: consume the candidate's initial prefix -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.ParameterCandidate

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Impl.Ffdh.X86_64.ParameterCandidate
open VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.Rsa.X86_64 VG.Proof.MlKem.X86_64

theorem consumeCandidate_ok {p : CandidateP} {s : State}
    (h : CandidateTape p 0 s) (hdi : s.gpr .rdi = p.B) (havail : p.k ≤ p.rand.length) :
    WP isa (.block consumeCandidate) s fun t => CandidateTape p p.k t ∧
      CandidateSaved p s.mem t.mem ∧ CandidateFrame p s.mem t.mem ∧ Keep mmRegs s t ∧
      Spec.Rsa.bytesAt t.mem p.op p.k = Spec.Rsa.bytesAt s.mem p.op p.k := by
  have hrd : ∀ j < 32, InRegions (s.rd ++ s.wr) (off p.B (8 * j)) 8 :=
    fun j hj => h.base.scr.ld (by omega_using [hj, h.base.header_room])
  have hwr : ∀ j < 32, InRegions s.wr (off p.B (8 * j)) 8 :=
    fun j hj => h.base.scr.st (by omega_using [hj, h.base.header_room])
  have hlen := h.base.hdr (oLen, BitVec.ofNat 64 p.k) (by simp [CandidateP.headers])
  have hptr : word s.mem p.B (8 * oRandPtr) = p.rp := by simpa [off] using h.ptr
  have hleft : word s.mem p.B (8 * oRandLeft) = BitVec.ofNat 64 p.rand.length := by simpa using h.left
  have hsub : BitVec.ofNat 64 p.rand.length - BitVec.ofNat 64 p.k = BitVec.ofNat 64 (p.rand.length - p.k) :=
    BitVec.ofNat_sub_ofNat_of_le _ _ (by omega_using [h.base.widths.2]) havail
  refine WP.mono (WP.keep [.rax, .rcx] (Q := fun t => t.mem = advanceMem s.mem p.B p.rp p.k p.rand.length 0)
    (by
      xrun [consumeCandidate, advanceMem, State.ea, hdr, hdi, hdrOff, hlen, hptr, hleft,
        hrd oLen (by decide), hrd oRandPtr (by decide), hrd oRandLeft (by decide),
        hwr oRandPtr (by decide), hwr oRandLeft (by decide), hwr oUsed (by decide),
        hdrStore_hdr _ _ _ (i := oRandPtr) (k := oRandLeft) (by decide) (by decide) (by decide), hsub]
      simp only [Nat.zero_add, off]) rfl) fun t ⟨hm, k⟩ => ?_
  have hf : Frm p.B [(8 * oRandPtr, 24)] s.mem t.mem := by rw [hm]; exact advanceMem_frame _ _ _ _ _ _
  have hscr : InScr p.B p.Z s.mem t.mem := InScr.of_frm hf (by
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    change 120 ≤ p.Z
    omega_using [h.base.header_room])
  have hs : CandidateSaved p s.mem t.mem := by
    intro j hj
    exact hf.word_eq (by
      intro r hr
      simp only [List.mem_singleton] at hr
      subst hr
      left
      change 8 * j + 8 ≤ 96
      omega_using [hj]) (by omega_using [hj])
  have hbase := h.base.keep (CandidateFrame.of_scr hscr) hs k ((k.gpr (by decide)).trans h.base.sp)
  refine ⟨⟨hbase, havail, ?_, ?_, ?_⟩, hs, CandidateFrame.of_scr hscr, k.mono (by decide), h.base.output_eq hscr⟩
  · rw [hm]; exact advanceMem_ptr _ _ _ _ _ _
  · rw [hm]; exact advanceMem_left _ _ _ _ _ _
  · rw [hm]; simpa only [Nat.zero_add] using advanceMem_used s.mem p.B p.rp p.k p.rand.length 0

end VG.Proof.Ffdh.X86_64.ParameterCandidate

end

end

/-! # FFDH parameter generation on x86-64: generator policy at the p phase

The check accepts p only if, besides the generator's congruence, q =
(p − 1)/2 is odd and neither 3, 5 nor 17 divides p or q, all of which the
trial division of p and q that follows would reject: `congruent_sieved`. -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.ParameterCandidate

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Impl.Rsa.X86_64.Crt VG.Impl.Ffdh.X86_64.ParameterCandidate
open VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.Rsa.X86_64 VG.Proof.MlKem.X86_64

/-- What the generator check accepts: the generator's congruence (`screen`
implies it) and `screen`. -/
def CandidateP.congruent (p : CandidateP) : Bool :=
  Spec.Ffdh.generationShape p.bits p.gen p.P && screen p.gen p.P

private theorem fin2 : ∀ r < 255, r % 3 = 2 ∧ 2 ≤ r % 5 ∧ 2 ≤ r % 17 → r ∈ allowed2 := by
  decide +kernel

private theorem fin5 : ∀ r < 255, r % 3 = 2 ∧ (r % 5 = 2 ∨ r % 5 = 3) ∧ 2 ≤ r % 17 → r ∈ allowed5 := by
  decide +kernel

private theorem tab_small : VG.Impl.RsaKeyGen.tabEntry 0 = 3 ∧ VG.Impl.RsaKeyGen.tabEntry 1 = 5 ∧
    VG.Impl.RsaKeyGen.tabEntry 5 = 17 := by
  unfold VG.Impl.RsaKeyGen.tabEntry VG.Impl.RsaKeyGen.slots
  rw [VG.Impl.RsaKeyGen.primes.lit_eq]
  exact ⟨rfl, rfl, rfl⟩

private theorem small_of_primeShape {v : Nat} (hv : 8161 < v) (ho : v % 2 = 1)
    (h : Spec.Ffdh.primeShape v = true) : v % 3 ≠ 0 ∧ v % 5 ≠ 0 ∧ v % 17 ≠ 0 := by
  rw [VG.Proof.Ffdh.ParameterCandidate.primeShape_sieve hv ho] at h
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false, List.mem_range, beq_iff_eq] at h
  obtain ⟨h3, h5, h17⟩ := tab_small
  exact ⟨by simpa only [h3] using h 0 (by decide), by simpa only [h5] using h 1 (by decide),
    by simpa only [h17] using h 5 (by decide)⟩

private theorem odd_of_primeShape {v : Nat} (h : Spec.Ffdh.primeShape v = true) : v % 2 = 1 := by
  unfold Spec.Ffdh.primeShape at h
  exact beq_iff_eq.mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).2

/-- q = (p − 1)/2 is divisible by an odd s exactly when p ≡ 1 mod s. -/
private theorem half3 {P : Nat} (h : P % 2 = 1) (hq : (P - 1) / 2 % 3 ≠ 0) : P % 3 ≠ 1 := by omega_using [h, hq]
private theorem half5 {P : Nat} (h : P % 2 = 1) (hq : (P - 1) / 2 % 5 ≠ 0) : P % 5 ≠ 1 := by omega_using [h, hq]
private theorem half17 {P : Nat} (h : P % 2 = 1) (hq : (P - 1) / 2 % 17 ≠ 0) : P % 17 ≠ 1 := by omega_using [h, hq]
private theorem half2 {P : Nat} (h : P % 2 = 1) (hq : (P - 1) / 2 % 2 = 1) : P % 4 = 3 := by omega_using [h, hq]

/-- A candidate with the generator's congruence whose p and q have the
sieved shape passes `screen`. -/
theorem screen_of_shape {bits generator P : Nat} (hgen : generator = 2 ∨ generator = 5)
    (hodd : P % 2 = 1) (hP : 8161 < P) (hQ : 8161 < (P - 1) / 2)
    (hs : Spec.Ffdh.generationShape bits generator P = true)
    (hp : Spec.Ffdh.primeShape P = true) (hq : Spec.Ffdh.primeShape ((P - 1) / 2) = true) :
    screen generator P = true := by
  obtain ⟨p3, p5, p17⟩ := small_of_primeShape hP hodd hp
  have qodd := odd_of_primeShape hq
  obtain ⟨q3, q5, q17⟩ := small_of_primeShape hQ qodd hq
  have e3 := half3 hodd q3
  have e5 := half5 hodd q5
  have e17 := half17 hodd q17
  have e4 := half2 hodd qodd
  have hr : P % 255 < 255 := Nat.mod_lt _ (by decide)
  have m3 : P % 255 % 3 = P % 3 := Nat.mod_mod_of_dvd P (by decide)
  have m5 : P % 255 % 5 = P % 5 := Nat.mod_mod_of_dvd P (by decide)
  have m17 : P % 255 % 17 = P % 17 := Nat.mod_mod_of_dvd P (by decide)
  rcases hgen with rfl | rfl
  · have h24 : P % 24 = 11 := by
      unfold Spec.Ffdh.generationShape at hs
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ite_true] at hs
      exact hs.2
    have h8 : P % 8 = 3 := by omega_using [h24]
    have hscreen : screen 2 P = (decide (P % 8 = 3) && decide (P % 255 ∈ allowed2)) :=
      ite_eq_left_of_eq_true _ _ (eq_true rfl)
    rw [hscreen, h8, show decide ((3 : Nat) = 3) = true from rfl, Bool.true_and]
    exact decide_eq_true <| fin2 (P % 255) hr ⟨by omega_using [m3, p3, e3], by omega_using [m5, p5, e5],
      by omega_using [m17, p17, e17]⟩
  · have h10 : P % 10 = 3 ∨ P % 10 = 7 := by
      unfold Spec.Ffdh.generationShape at hs
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true,
        show ((5 : Nat) == 2) = false from rfl, Bool.false_eq_true, ite_false, true_and] at hs
      exact hs.2
    have hscreen : screen 5 P = (decide (P % 4 = 3) && decide (P % 255 ∈ allowed5)) :=
      ite_eq_right_of_eq_false _ _ (eq_false (by decide))
    rw [hscreen, e4, show decide ((3 : Nat) = 3) = true from rfl, Bool.true_and]
    exact decide_eq_true <| fin5 (P % 255) hr ⟨by omega_using [m3, p3, e3], by omega_using [m5, h10],
      by omega_using [m17, p17, e17]⟩

/-- Rejecting by `screen` before the sieve rejects nothing the sieve accepts. -/
theorem congruent_sieved {p : CandidateP} (hb : 512 ≤ p.bits) (hgen : p.gen = 2 ∨ p.gen = 5) :
    ((p.congruent && p.sieved p.P) && p.sieved p.Q) =
      ((Spec.Ffdh.generationShape p.bits p.gen p.P && p.sieved p.P) && p.sieved p.Q) := by
  obtain ⟨hodd, hl, hu⟩ := VG.Proof.Ffdh.ParameterCandidate.candidate_shape (bits := p.bits) (by omega_using [hb])
    (Spec.Rsa.os2ip p.prefix)
  obtain ⟨hql, -⟩ := VG.Proof.Ffdh.ParameterCandidate.half_shape (by omega_using [hb]) hodd hl hu
  have h13 : 2 ^ 13 ≤ 2 ^ (p.bits - 2) := Nat.pow_le_pow_right (by decide) (by omega_using [hb])
  have h14 : 2 ^ 13 ≤ 2 ^ (p.bits - 1) := Nat.pow_le_pow_right (by decide) (by omega_using [hb])
  change p.P % 2 = 1 at hodd
  change 2 ^ (p.bits - 1) ≤ p.P at hl
  change 2 ^ (p.bits - 2) ≤ (p.P - 1) / 2 at hql
  unfold CandidateP.congruent
  cases hs : Spec.Ffdh.generationShape p.bits p.gen p.P <;>
    cases hsp : p.sieved p.P <;> cases hsq : p.sieved p.Q <;> simp only [Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true]
  unfold CandidateP.sieved at hsp hsq
  exact screen_of_shape hgen hodd (by omega_using [h14, hl]) (by unfold CandidateP.Q at hsq; omega_using [h13, hql]) hs
    ((Bool.and_eq_true _ _).mp hsp).1 ((Bool.and_eq_true _ _).mp hsq).1

theorem generatorCheck_state_ok {p : CandidateP} {used : Nat} {c : Checks} {s : State} {mi : BitVec 64}
    (h : CandidateTape p used s)
    (hg : Good s (off p.B 256) (p.Z - 256) (p.phaseWords false) mi)
    (hp : PhaseHeader p false c s)
    (hn : wv s.mem (off p.B 256) (slot (p.phaseWords false) aN) (p.phaseWords false) = p.P) :
    WP isa (.seq (.block [.mov .rax (.mem (hdr sLink)), .mov .rdx (.mem (ws .rax oGen))]) generatorCheck) s
      fun t => CandidateTape p used t ∧
        Good t (off p.B 256) (p.Z - 256) (p.phaseWords false) mi ∧ PhaseHeader p false c t ∧
        wv t.mem (off p.B 256) (slot (p.phaseWords false) aN) (p.phaseWords false) = p.P ∧
        t.zf = some p.congruent ∧
        t.mem = s.mem ∧ Keep mmRegs s t := by
  have hgen := h.base.hdr (oGen, BitVec.ofNat 64 p.gen) (by simp [CandidateP.headers])
  have hrd := h.base.scr.ld (show 8 * oGen + 8 ≤ p.Z by
    change 88 ≤ p.Z
    omega_using [h.base.header_room])
  have hlinkrd := hg.scr.ld (show 8 * sLink + 8 ≤ p.Z - 256 by
    have hz := (h.base.phase_dims false).z
    change 136 ≤ p.Z - 256
    unfold slot hdrBytes at hz
    omega_using [hz])
  refine WP.seq (WP.mono (WP.keep [.rax, .rdx] (Q := fun u =>
    u.gpr .rdx = BitVec.ofNat 64 p.gen ∧ u.mem = s.mem)
    (by xrun [State.ea, hdr, ws, hg.rdi, hdrOff, hp.link, hgen, hrd, hlinkrd]) rfl)
    fun u ⟨⟨hdx, hm⟩, ku⟩ => ?_)
  have hgu : Good u (off p.B 256) (p.Z - 256) (p.phaseWords false) mi :=
    ⟨hg.scr.congr ku.2.2, (ku.gpr (by decide)).trans hg.rdi, by rw [hm]; exact hg.hdr⟩
  have hbit : Spec.RsaKeyGen.bitLength p.P = p.bits :=
    VG.Proof.Ffdh.ParameterCandidate.candidate_bitLength (by omega_using [h.base.bits1]) _ |>.1
  refine WP.mono (generatorCheck_ok hgu (h.base.phase_dims false).z
    (by omega_using [(h.base.phase_room false).1]) (by omega_using [(h.base.phase_room false).2.1])
    h.base.bits1 h.base.bits2 (by rw [hm, hn]; exact hbit) h.base.gen hdx)
    fun t ⟨hz, hmt, kt⟩ => ?_
  have hmem : t.mem = s.mem := hmt.trans hm
  have kk : Keep mmRegs s t := (ku.trans kt).mono (by decide)
  have hf : CandidateFrame p s.mem t.mem := by rw [hmem]; exact CandidateFrame.refl _ _
  have hh : ∀ j < 15, word t.mem p.B (8 * j) = word s.mem p.B (8 * j) := fun _ _ => by rw [hmem]
  refine ⟨h.keep hf hh kk ((kk.gpr (by decide)).trans h.base.sp),
    ⟨hg.scr.congr kk.2.2, (kk.gpr (by decide)).trans hg.rdi, by rw [hmem]; exact hg.hdr⟩,
    ⟨by rw [hmem]; exact hp.bits, by rw [hmem]; exact hp.len,
      by rw [hmem]; exact hp.checks, by rw [hmem]; exact hp.link⟩, by simpa only [hmem] using hn,
    by simpa only [hm, hn, CandidateP.congruent] using hz, hmem, kk⟩

end VG.Proof.Ffdh.X86_64.ParameterCandidate

end

end

/-! # FFDH parameter candidates on x86-64: the screen on p's octets

`outerScreen` decides `screen` from the octets of p in the output buffer,
before any workspace is set up: their sum is p modulo 255 (256 ≡ 1), and the
last octet is p modulo 256. -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.ParameterCandidate

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.Bignum.X86_64 (hdr at0)
open VG.Impl.Ffdh.X86_64.ParameterCandidate

private theorem bytesAt_snoc (m : Mem) (p : Addr) (n : Nat) :
    Spec.Rsa.bytesAt m p (n + 1) = Spec.Rsa.bytesAt m p n ++ [m (off p n)] := by
  simp [Spec.Rsa.bytesAt, List.range_succ, off]

private theorem os2ip_snoc' (l : List Byte) (b : Byte) :
    Spec.Rsa.os2ip (l ++ [b]) = 256 * Spec.Rsa.os2ip l + b.toNat := by
  simp only [Spec.Rsa.os2ip, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- After `j` octets of the sum. -/
structure SumInv (s₀ : State) (op : Addr) (n j : Nat) (t : State) : Prop where
  keep : Keep [.rax, .rsi, .r10, .rcx] s₀ t
  mem : t.mem = s₀.mem
  ptr : t.gpr .r10 = off op j
  count : t.gpr .rcx = BitVec.ofNat 64 (n - j)
  sum : (t.gpr .rsi).toNat % 255 = Spec.Rsa.os2ip (Spec.Rsa.bytesAt s₀.mem op j) % 255
  small : (t.gpr .rsi).toNat ≤ 255 * j

theorem sumStep_ok {s₀ t : State} {op : Addr} {n j : Nat} (hn : n < 2 ^ 31) (hj : j < n)
    (hrd : ∀ i < n, InRegions (s₀.rd ++ s₀.wr) (off op i) 1) (h : SumInv s₀ op n j t) :
    WP isa (.block sumByte) t fun u => u.zf = some (decide (j + 1 = n)) ∧ SumInv s₀ op n (j + 1) u := by
  have hrd' : InRegions (t.rd ++ t.wr) (off op j) 1 := by rw [h.keep.2.1, h.keep.2.2]; exact hrd j hj
  have hb := (s₀.mem (off op j)).isLt
  refine WP.mono (WP.keep [.rax, .rsi, .r10, .rcx] (Q := fun u =>
    u.zf = some (decide (j + 1 = n)) ∧ u.gpr .r10 = off op (j + 1) ∧
      u.gpr .rcx = BitVec.ofNat 64 (n - (j + 1)) ∧
      (u.gpr .rsi).toNat = (t.gpr .rsi).toNat + (s₀.mem (off op j)).toNat ∧ u.mem = t.mem) ?_ rfl)
    fun u ⟨⟨hz, hp, hc, hs, hm⟩, k⟩ => ⟨hz, (h.keep.trans k).mono (by decide), hm.trans h.mem, hp, hc, ?_, ?_⟩
  · unfold sumByte
    have hsmall := h.small
    have hp1 : off op j + 1 = off op (j + 1) := by
      simp only [off, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    have hz0 : BitVec.ofInt 64 0 = 0#64 := rfl
    xrun [State.ea, at0, h.ptr, hz0, BitVec.add_zero, hrd', h.mem, h.count, sx1, hp1]
    have hsub : BitVec.ofNat 64 (n - j) - 1 = BitVec.ofNat 64 (n - (j + 1)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have : (1 : BitVec 64).toNat = 1 := rfl
      rw [this]; omega_using [hj]
    rw [hsub]
    refine ⟨?_, rfl, ?_⟩
    · rw [show (BitVec.ofNat 64 (n - (j + 1)) == 0) = (BitVec.ofNat 64 (n - (j + 1)) - BitVec.ofNat 64 0 == 0)
        by rw [BitVec.sub_zero], ofNat_sub_beq (by omega_using [hn]) (by omega_using [])]
      simp only [decide_eq_decide]
      omega_using [hj]
    · rw [BitVec.toNat_add, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega_using [] : BitVec.toNat (s₀.mem (off op j)) < 2 ^ 64)]
      have := (t.gpr .rsi).isLt
      omega_using [hn, hj, hsmall]
  · rw [hs, bytesAt_snoc, os2ip_snoc', Nat.add_mod, h.sum, ← Nat.add_mod]
    omega_using []
  · rw [hs]; have := h.small; omega_using [this]

theorem sumLoop_ok {s : State} {op : Addr} {n : Nat} (hn1 : 1 ≤ n) (hn : n < 2 ^ 31)
    (hp : s.gpr .r10 = op) (hc : s.gpr .rcx = BitVec.ofNat 64 n) (hsi : s.gpr .rsi = 0)
    (hrd : ∀ i < n, InRegions (s.rd ++ s.wr) (off op i) 1) :
    WP isa (.loop (.block sumByte) .ne) s (SumInv s op n n) :=
  wp_upto (a := 0) (by omega_using [hn1]) (SumInv s op n)
    (fun j _ hj t ht => sumStep_ok hn hj hrd ht) (fun _ h => h)
    ⟨Keep.refl _ _, rfl, by rw [hp]; simp [off], by rw [hc, Nat.sub_zero],
      by rw [hsi]; simp [Spec.Rsa.bytesAt, Spec.Rsa.os2ip], by rw [hsi]; simp⟩

private theorem os2ip_low {m : Mem} {op : Addr} {n k : Nat} (hn : 1 ≤ n) (hk : k ≤ 8) :
    Spec.Rsa.os2ip (Spec.Rsa.bytesAt m op n) % 2 ^ k = (m (off op (n - 1))).toNat % 2 ^ k := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega_using [hn]⟩
  rw [bytesAt_snoc, os2ip_snoc', Nat.add_sub_cancel]
  have hd : 2 ^ k ∣ 256 := by
    have := Nat.pow_dvd_pow 2 hk; simpa using this
  obtain ⟨c, hc⟩ := hd
  rw [hc, Nat.mul_assoc, Nat.mul_add_mod]

/-- `lowByte (2 ^ k - 1)`: ZF iff RAX is 1 and the octet before R10 is 3
modulo `2 ^ k`. -/
theorem lowByte_ok {s : State} {op : Addr} {n : Nat} {b : Bool} (k : Nat) (hk : 2 ≤ k) (hk' : k ≤ 8)
    (hn : 1 ≤ n) (hn' : n < 2 ^ 31) (hp : s.gpr .r10 = off op n)
    (hrd : InRegions (s.rd ++ s.wr) (off op (n - 1)) 1) (hax : s.gpr .rax = if b then 1 else 0) :
    WP isa (.block (lowByte (2 ^ k - 1))) s fun t =>
      t.zf = some (b && decide ((s.mem (off op (n - 1))).toNat % 2 ^ k = 3)) ∧ t.mem = s.mem ∧
        Keep [.rax, .rcx, .rdx] s t := by
  refine WP.mono (WP.keep [.rax, .rcx, .rdx] (Q := fun t =>
    t.zf = some (b && decide ((s.mem (off op (n - 1))).toNat % 2 ^ k = 3)) ∧ t.mem = s.mem) ?_ rfl)
    fun t ⟨⟨hz, hm⟩, kk⟩ => ⟨hz, hm, kk⟩
  have hm1 : BitVec.ofNat 64 n + BitVec.ofInt 64 (-1) = BitVec.ofNat 64 (n - 1) := by
    have : BitVec.ofInt 64 (-1) = BitVec.allOnes 64 := by decide
    rw [this]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_allOnes]; omega
  have hea : off op n + BitVec.ofInt 64 (-1) = off op (n - 1) := by
    rw [off, BitVec.add_assoc, hm1]
  have h4 : 4 ≤ 2 ^ k := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) hk; simpa using this
  have h8 : 2 ^ k ≤ 256 := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) hk'; simpa using this
  have hmask : 2 ^ k - 1 < 2 ^ 31 := by omega_using [h8]
  generalize hx : s.mem (off op (n - 1)) = x
  have hlow : ((x.setWidth 64 &&& BitVec.signExtend 64 (BitVec.ofNat 32 (2 ^ k - 1))) -
      (3 : BitVec 64) == 0) = decide (x.toNat % 2 ^ k = 3) := by
    have hand : (x.setWidth 64 &&& BitVec.signExtend 64 (BitVec.ofNat 32 (2 ^ k - 1))).toNat = x.toNat % 2 ^ k := by
      rw [sx_ofNat hmask, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := x.isLt; omega_using []), Nat.mod_eq_of_lt (by omega_using [h8]),
        Nat.and_two_pow_sub_one_eq_mod]
    rw [sub_beq_zero]
    by_cases h : x.toNat % 2 ^ k = 3
    · simp only [h, decide_true, beq_iff_eq]
      apply BitVec.eq_of_toNat_eq; rw [hand, h]; rfl
    · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
      intro he; apply h; rw [← hand, he]; rfl
  unfold lowByte
  cases b <;> by_cases h : x.toNat % 2 ^ k = 3 <;>
    xrun [State.ea, hp, hea, hrd, hx, hax, sx_ofNat (show 3 < 2 ^ 31 by decide), hlow, h, execCmov, eval, BitVec.xor_self,
      BitVec.setWidth_zero, Bool.not_true, Bool.not_false]

/-- p's octets in the output buffer: `outerScreen` decides `screen` from them. -/
abbrev outP (p : CandidateP) (m : Mem) : Nat := Spec.Rsa.os2ip (Spec.Rsa.bytesAt m p.op p.k)

theorem byteScreen_ok {p : CandidateP} {used : Nat} {s : State} {vals : List Nat} {k : Nat}
    (h : CandidateTape p used s) (hdi : s.gpr .rdi = p.B) (hvals : ∀ v ∈ vals, v < 2 ^ 31)
    (hk : 2 ≤ k) (hk' : k ≤ 8) :
    WP isa (byteScreen vals k) s fun t =>
      t.zf = some (decide (outP p s.mem % 255 ∈ vals) && decide (outP p s.mem % 2 ^ k = 3)) ∧
      t.mem = s.mem ∧ Keep [.rax, .rcx, .rdx, .rsi, .r10] s t := by
  have hrdh : ∀ j < 32, InRegions (s.rd ++ s.wr) (off p.B (8 * j)) 8 :=
    fun j hj => h.base.scr.ld (by omega_using [hj, h.base.header_room])
  have hOut := h.base.hdr (oOut, p.op) (by simp [CandidateP.headers])
  have hLen := h.base.hdr (oLen, BitVec.ofNat 64 p.k) (by simp [CandidateP.headers])
  have hw := h.base.widths
  have hout : ∀ i < p.k, InRegions (s.rd ++ s.wr) (off p.op i) 1 := fun i hi =>
    let ⟨r, hr, hc⟩ := h.base.out.wr i hi; ⟨r, List.mem_append_right _ hr, hc⟩
  unfold byteScreen
  refine WP.seq (WP.mono (WP.keep [.r10, .rcx, .rsi] (Q := fun u =>
    u.gpr .r10 = p.op ∧ u.gpr .rcx = BitVec.ofNat 64 p.k ∧ u.gpr .rsi = 0 ∧ u.mem = s.mem)
    (by xrun [State.ea, hdr, hdi, hdrOff, hOut, hLen, hrdh oOut (by decide), hrdh oLen (by decide),
      BitVec.xor_self, BitVec.setWidth_zero]) rfl)
    fun u ⟨⟨hp, hc, hsi, hm⟩, k₁⟩ => ?_)
  have hout' : ∀ i < p.k, InRegions (u.rd ++ u.wr) (off p.op i) 1 := fun i hi => by
    rw [k₁.2.1, k₁.2.2]; exact hout i hi
  refine WP.seq (WP.mono (sumLoop_ok (by omega_using [hw]) (by omega_using [hw]) hp hc hsi hout') fun v hv => ?_)
  refine WP.block_append (WP.block_append (WP.mono (reduce255_ok v) fun x ⟨hx, hmx, kx⟩ => ?_))
  have hr : (x.gpr .rsi).toNat = outP p s.mem % 255 := by
    rw [hx, hv.sum, hm]
  have hsi' : x.gpr .rsi = BitVec.ofNat 64 (outP p s.mem % 255) := by
    rw [← hr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine WP.mono (memberFlag_ok (by omega_arith) hvals hsi') fun y ⟨hy, hmy, ky⟩ => ?_
  have hp' : y.gpr .r10 = off p.op p.k := by rw [ky.gpr (by decide), kx.gpr (by decide), hv.ptr]
  have hrd' : InRegions (y.rd ++ y.wr) (off p.op (p.k - 1)) 1 := by
    rw [ky.2.1, ky.2.2, kx.2.1, kx.2.2, hv.keep.2.1, hv.keep.2.2]; exact hout' _ (by omega_using [hw])
  refine WP.mono (lowByte_ok k hk hk' (by omega_using [hw]) (by omega_using [hw]) hp' hrd' hy) fun t ⟨hz, hmt, kt⟩ =>
    ⟨?_, hmt.trans (hmy.trans (hmx.trans (hv.mem.trans hm))), ?_⟩
  · rw [hz, hmy, hmx, hv.mem, hm, ← os2ip_low (by omega_using [hw]) hk']
  · exact ((((k₁.trans hv.keep).trans kx).trans ky).trans kt).mono (by decide)

/-- `outerScreen`: ZF is `screen` of p's octets. -/
theorem outerScreen_ok {p : CandidateP} {used : Nat} {s : State}
    (h : CandidateTape p used s) (hdi : s.gpr .rdi = p.B) :
    WP isa outerScreen s fun t => t.zf = some (screen p.gen (outP p s.mem)) ∧ t.mem = s.mem ∧
      Keep [.rax, .rcx, .rdx, .rsi, .r10] s t := by
  have hrdh : ∀ j < 32, InRegions (s.rd ++ s.wr) (off p.B (8 * j)) 8 :=
    fun j hj => h.base.scr.ld (by omega_using [hj, h.base.header_room])
  have hGen := h.base.hdr (oGen, BitVec.ofNat 64 p.gen) (by simp [CandidateP.headers])
  unfold outerScreen
  refine WP.seq (WP.mono (WP.keep [.rdx] (Q := fun u => u.zf = some (decide (p.gen = 2)) ∧ u.mem = s.mem)
    (by
      xrun [State.ea, hdr, hdi, hdrOff, hGen, hrdh oGen (by decide)]
      exact ofNat_sub_beq (N := 2) (by rcases h.base.gen with h | h <;> rw [h] <;> decide) (by decide)) rfl)
    fun u ⟨⟨hz, hm⟩, k₁⟩ => ?_)
  have hu : CandidateTape p used u := (h.same_mem hm k₁ (by decide)).1
  have hdu : u.gpr .rdi = p.B := (k₁.gpr (by decide)).trans hdi
  refine WP.ite (decide (p.gen = 2)) (by simp [eval, hz]) (fun hg => ?_) (fun hg => ?_)
  · have hg' : p.gen = 2 := of_decide_eq_true hg
    refine WP.mono (byteScreen_ok hu hdu allowed2_lt (by decide) (by decide)) fun t ⟨hz', hmt, kt⟩ =>
      ⟨?_, hmt.trans hm, (k₁.trans kt).mono (by decide)⟩
    rw [hz', hm]; simp only [screen, hg', ite_true, Bool.and_comm, show (2 : Nat) ^ 3 = 8 from rfl]
  · have hg' : ¬ p.gen = 2 := of_decide_eq_false hg
    refine WP.mono (byteScreen_ok hu hdu allowed5_lt (by decide) (by decide)) fun t ⟨hz', hmt, kt⟩ =>
      ⟨?_, hmt.trans hm, (k₁.trans kt).mono (by decide)⟩
    rw [hz', hm]; simp only [screen, hg', ite_false, Bool.and_comm, show (2 : Nat) ^ 2 = 4 from rfl]

end VG.Proof.Ffdh.X86_64.ParameterCandidate
