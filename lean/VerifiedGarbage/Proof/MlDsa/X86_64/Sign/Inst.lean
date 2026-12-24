module

public import VerifiedGarbage.Proof.Framework.X86_64.Taint
public import VerifiedGarbage.Proof.MlDsa.Arith.Representation
public import VerifiedGarbage.Proof.MlDsa.Sign.Bounds
public import VerifiedGarbage.Proof.MlDsa.Sign.Iter
public import VerifiedGarbage.Proof.MlDsa.SmallBits
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.AddWindows
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Backend
public import VerifiedGarbage.Proof.MlDsa.X86_64.Pack.HintPack
public import VerifiedGarbage.Proof.MlDsa.X86_64.Pack.SimpleBitPack
public import VerifiedGarbage.Proof.MlDsa.X86_64.Pack.Unpack
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.BallCT
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.M4Verified
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejNttShortCT
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.Glue
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.Prims
public import VerifiedGarbage.Proof.MlKem.Bits
public import VerifiedGarbage.Spec.MlDsa
public import VerifiedGarbage.Spec.Sha3
public import VerifiedGarbage.TCB.X86_64.Target
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.MlDsa.Pack.Bits
import VerifiedGarbage.Proof.MlDsa.Sign.Leak
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.VMem
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
import VerifiedGarbage.Proof.MlKem.X86_64.YLanes
import VerifiedGarbage.Proof.Mont.Read
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.AddWindows

/-!
# ML-DSA on x86-64: `vg_mldsa_windows` and `vg_mldsa_small_table{2,4}`
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Arith.SmallF

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Arith
open VG.Impl.MlDsa.X86_64.Arith.Small
open VG.Proof.MlDsa.Arith
open VG.Proof.MlDsa.X86_64.Arith
open VG.Proof.MlDsa.X86_64.Arith.AddWindows (Gp relCount taintEx)
open VG.Proof.MlKem.X86_64 (Keep ifp ifn GOnly wp_countdown ofNat64_pred read_zero WP.keep writesIn writesOnly_of gprPreserved_of Rel2 relInv relStart taintRel add_ofNat_zero)
open VG.Spec.MlDsa (q)
open VG.Proof.MlDsa.SmallBits hiding ifp ifn
open VG.Proof.MlDsa (coeffAt winOffs ChalAt windowsContract windowsSig TableOf tabB smallTableContract smallTableSig)

/-! ## `vg_mldsa_windows` -/

/-- `vg_mldsa_windows(c = rdi, w = rsi)`. -/
def wdK : Contract isa where
  pre s := s.rd = [pR (s.gpr .rdi)] ∧ s.wr = [⟨s.gpr .rsi, 244⟩] ∧ (pR (s.gpr .rdi)).Disjoint ⟨s.gpr .rsi, 244⟩ ∧
    (retR s).Disjoint ⟨s.gpr .rsi, 244⟩ ∧
    ChalAt s.mem (s.gpr .rdi)
  post s s' := ∀ k < (winOffs (fun i => (coeffAt s.mem (s.gpr .rdi) i).toNat) 256).length,
    (coeffAt s'.mem (s.gpr .rsi) k).toNat = (winOffs (fun i => (coeffAt s.mem (s.gpr .rdi) i).toNat) 256).getD k 0
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧
    Spec.MlDsa.leakBytes (Spec.Sha3.bytesAt s₁.mem (s₁.gpr .rdi) 1024) = Spec.MlDsa.leakBytes (Spec.Sha3.bytesAt s₂.mem (s₂.gpr .rdi) 1024)

/-- The offsets of the first `i` coefficients. -/
abbrev ofs (σ : State) (i : Nat) : List Nat := winOffs (fun i => (coeffAt σ.mem (σ.gpr .rdi) i).toNat) i

/-- Whether coefficient `i` is not 0. -/
abbrev nz (σ : State) (i : Nat) : Bool := decide (coeffAt σ.mem (σ.gpr .rdi) i ≠ 0)

/-! ### The mask -/

/-- Eight bytes of 0 or 1. -/
abbrev T8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : BitVec 64 := BitVec.ofNat 64 (b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat + 2 ^ 24 * b3.toNat +
  2 ^ 32 * b4.toNat + 2 ^ 40 * b5.toNat + 2 ^ 48 * b6.toNat + 2 ^ 56 * b7.toNat)

theorem T8_bit : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool, ∀ i < 64, (T8 b0 b1 b2 b3 b4 b5 b6 b7).getLsbD i =
    (decide (i % 8 = 0) && [b0, b1, b2, b3, b4, b5, b6, b7].getD (i / 8) false) := by decide +kernel

theorem T8_mul : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool, ∀ i < 64, ((T8 b0 b1 b2 b3 b4 b5 b6 b7 * 0x0102040810204080) >>> 56).getLsbD i =
    [b0, b1, b2, b3, b4, b5, b6, b7].getD i false := by decide +kernel

theorem getD8 (g : Nat → Bool) {i : Nat} (hi : i < 8) : [g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7].getD i false = g i := by
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

/-- The product's bits. -/
theorem mask_mul {x : BitVec 64} {g : Nat → Bool} (h : ∀ i < 64, x.getLsbD i = (decide (i % 8 = 0) && g (i / 8))) {i : Nat} (hi : i < 8) :
    ((x * 0x0102040810204080) >>> 56).getLsbD i = g i := by
  have e : x = T8 (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) (g 7) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [h i hi, T8_bit _ _ _ _ _ _ _ _ i hi, getD8 g (by omega_using [hi])]
  rw [e, T8_mul _ _ _ _ _ _ _ _ i (by omega_using [hi]), getD8 g hi]

/-- The low bit of a coefficient's byte. -/
theorem sat_bit {x : BitVec 32} (hx : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = q - 1) : (satSignedByte (satSignedWord x)).getLsbD 0 = decide (x ≠ 0) := by
  have e : x = 0 ∨ x = 1 ∨ x = 8380416 := by
    rcases hx with h | h | h
    · exact .inl (BitVec.eq_of_toNat_eq h)
    · exact .inr (.inl (BitVec.eq_of_toNat_eq h))
    · exact .inr (.inr (BitVec.eq_of_toNat_eq h))
  rcases e with rfl | rfl | rfl <;> decide

theorem ones_bit : ∀ i < 64, (0x0101010101010101#64).getLsbD i = decide (i % 8 = 0) := by decide

/-- The low bits of the bytes of eight coefficients. -/
theorem pack_bits {X Y O : BitVec 128} {c : Nat → BitVec 32} (hc : ∀ k < 8, (c k).toNat = 0 ∨ (c k).toNat = 1 ∨ (c k).toNat = q - 1)
    (hX : ∀ k < 4, dword X k = c k) (hY : ∀ k < 4, dword Y k = c (4 + k)) (hO : O.extractLsb' 0 64 = 0x0101010101010101) :
    ∀ i < 64, ((XBinOp.eval .pand (XBinOp.eval .packsswb (XBinOp.eval .packssdw X Y) (XBinOp.eval .packssdw X Y)) O).extractLsb' 0 64).getLsbD i =
      (decide (i % 8 = 0) && decide (c (i / 8) ≠ 0)) := fun i hi => by
  have hk : i / 8 < 8 := by omega_using [hi]
  have ho : O.getLsbD i = decide (i % 8 = 0) := by
    have o := ones_bit i hi
    rwa [← show O.extractLsb' 0 64 = 0x0101010101010101#64 from hO, BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and, Nat.zero_add] at o
  have hw : word (XBinOp.eval .packssdw X Y) (i / 8) = satSignedWord (c (i / 8)) := by
    rw [word_packssdw _ _ hk]
    split
    · rename_i h; rw [hX _ h]
    · rename_i h; rw [hY _ (by omega_using [hk, h]), Nat.add_sub_cancel' (Nat.le_of_not_lt h)]
  rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and, Nat.zero_add]
  simp only [XBinOp.eval, BitVec.getLsbD_and]
  rw [ho, Bool.and_comm]
  by_cases h0 : i % 8 = 0
  · rw [decide_eq_true h0, Bool.true_and, Bool.true_and]
    have e : i = 8 * (i / 8) + 0 := by omega_using [h0]
    refine (congrArg _ e).trans ?_
    rw [getLsbD_ofBytes _ (by omega_using [hk]) (by decide), ifp hk]
    exact (congrArg (fun w => (satSignedByte w).getLsbD 0) hw).trans (sat_bit (hc _ hk))
  · rw [decide_eq_false h0, Bool.false_and, Bool.false_and]

/-- Clearing the lowest bit. -/
theorem clear_low {x : BitVec 64} (hx : x ≠ 0) {i : Nat} (hi : i < 64) :
    (x &&& (x + BitVec.ofInt 64 (-1))).getLsbD i = (x.getLsbD i && decide (i ≠ x.ctz.toNat)) := by
  have h1 := BitVec.getLsbD_true_ctz_of_ne_zero hx
  have h0 : ∀ j < x.ctz.toNat, x.getLsbD j = false := fun j hj => BitVec.getLsbD_false_of_lt_ctz hj
  generalize x.ctz.toNat = t at h0 h1 ⊢
  have hm : x.toNat % 2 ^ t = 0 := Nat.eq_of_testBit_eq fun j => by
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases h : j < t
    · rw [decide_eq_true h, Bool.true_and, BitVec.testBit_toNat, h0 j h]
    · rw [decide_eq_false h, Bool.false_and]
  have hd : x.toNat / 2 ^ t % 2 = 1 := by
    have := h1
    rwa [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff] at this
  have hp := Nat.two_pow_pos t
  have e : x.toNat = 2 ^ t * (2 * (x.toNat / 2 ^ t / 2) + 1) + 0 := by
    have a := Nat.div_add_mod x.toNat (2 ^ t)
    have b := Nat.div_add_mod (x.toNat / 2 ^ t) 2
    rw [hd] at b; rw [b, ← hm, a]
  generalize x.toNat / 2 ^ t / 2 = y at e
  have e' : (x + BitVec.ofInt 64 (-1)).toNat = 2 ^ t * (2 * y) + (2 ^ t - 1) := by
    have hl := x.isLt
    rw [BitVec.toNat_add, show (BitVec.ofInt 64 (-1)).toNat = 2 ^ 64 - 1 from rfl]
    rw [Nat.mul_add, Nat.mul_one, Nat.add_zero] at e
    generalize 2 ^ t * (2 * y) = u at e ⊢
    omega_using [e, hl, hp]
  rw [← BitVec.testBit_toNat, BitVec.toNat_and, Nat.testBit_and, e', Nat.testBit_two_pow_mul_add _ (Nat.sub_lt hp Nat.one_pos), ← BitVec.testBit_toNat, e,
    Nat.testBit_two_pow_mul_add _ hp]
  by_cases h : i < t
  · rw [ifp h, ifp h, Nat.zero_testBit, Bool.false_and, Bool.false_and]
  · rw [ifn h, ifn h]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt h) with rfl | h
    · rw [Nat.sub_self, Nat.testBit_zero, Nat.testBit_zero, Nat.mul_mod_right, decide_eq_false (fun h : t ≠ t => h rfl), Bool.and_false]; exact Bool.and_false _
    · obtain ⟨k, hk⟩ : ∃ k, i - t = k + 1 := ⟨i - t - 1, by omega_using [h]⟩
      rw [hk, Nat.testBit_succ, Nat.testBit_succ, show (2 * y + 1) / 2 = y by omega_using [], show 2 * y / 2 = y by omega_using [], Bool.and_self,
        decide_eq_true (Nat.ne_of_gt h), Bool.and_true]

/-! ### The windows of the first coefficients -/

theorem ofs_skip (c : Nat → Nat) (n : Nat) : ∀ k, (∀ i, n ≤ i → i < n + k → c i = 0) → winOffs c (n + k) = winOffs c n
  | 0, _ => rfl
  | k + 1, h => by
    rw [← Nat.add_assoc, winOffs, ifp (h (n + k) (Nat.le_add_right _ _) (Nat.lt_succ_self _)), List.append_nil]
    exact ofs_skip c n k fun i h1 h2 => h i h1 (Nat.lt_succ_of_lt h2)

/-- The offsets of the first `n` coefficients are written. -/
structure Wo (σ : State) (n : Nat) (s : State) : Prop where
  rsi : s.gpr .rsi = coeffAddr (σ.gpr .rsi) (ofs σ n).length
  out : ∀ k < (ofs σ n).length, (coeffAt s.mem (σ.gpr .rsi) k).toNat = (ofs σ n).getD k 0
  fr : Frame [⟨σ.gpr .rsi, 244⟩] σ.mem s.mem
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr

theorem Wo.same {σ : State} {n : Nat} {s s' : State} (h : Wo σ n s) (e : s'.gpr .rsi = s.gpr .rsi) (m : s'.mem = s.mem) (r : s'.rd = s.rd)
    (w : s'.wr = s.wr) : Wo σ n s' :=
  ⟨e.trans h.rsi, by rw [m]; exact h.out, by rw [m]; exact h.fr, r.trans h.rd, w.trans h.wr⟩

theorem Wo.skip {σ : State} {n : Nat} {s : State} (h : Wo σ n s) (k : Nat) (hz : ∀ i, n ≤ i → i < n + k → nz σ i = false) : Wo σ (n + k) s := by
  have e : ofs σ (n + k) = ofs σ n := ofs_skip _ _ _ fun i h1 h2 => by
    have := of_decide_eq_false (hz i h1 h2); rw [Classical.not_not.mp this]; rfl
  exact ⟨by rw [e]; exact h.rsi, by rw [e]; exact h.out, h.fr, h.rd, h.wr⟩

theorem ofs_len {σ : State} (hp : wdK.pre σ) {n : Nat} (hn : n ≤ 256) : (ofs σ n).length ≤ 60 := by
  have := ofs_mono (fun i => (coeffAt σ.mem (σ.gpr .rdi) i).toNat) n (256 - n)
  rw [Nat.add_sub_cancel' hn] at this
  exact Nat.le_trans this hp.2.2.2.2.len

/-- Coefficient `n`, which is not 0. -/
theorem Wo.next {σ : State} (hp : wdK.pre σ) {n : Nat} (hn : n < 256) {s s' : State} (h : Wo σ n s) (hz : nz σ n = true) {v : BitVec 32}
    (hv : v.toNat = 256 - n + if (coeffAt σ.mem (σ.gpr .rdi) n).toNat = 1 then 0 else 256) (hs : s'.gpr .rsi = s.gpr .rsi + 4)
    (hm : s'.mem = s.mem.writeW (s.gpr .rsi) v) (r : s'.rd = s.rd) (w : s'.wr = s.wr) : Wo σ (n + 1) s' := by
  have hL := ofs_len hp (Nat.le_of_lt hn)
  have hc0 : (coeffAt σ.mem (σ.gpr .rdi) n).toNat ≠ 0 := fun e => of_decide_eq_true hz (BitVec.eq_of_toNat_eq e)
  have hL' : ofs σ (n + 1) = ofs σ n ++ [256 - n + if (coeffAt σ.mem (σ.gpr .rdi) n).toNat = 1 then 0 else 256] := by
    rw [ofs, winOffs, ifn hc0]
  have hl : (ofs σ (n + 1)).length = (ofs σ n).length + 1 := by rw [hL', List.length_append]; rfl
  rw [h.rsi] at hm hs
  refine ⟨by rw [hs, hl]; exact coeffAddr_add _ _ 1, fun j hj => ?_, ?_, r.trans h.rd, w.trans h.wr⟩
  · rw [hm]
    by_cases e : j = (ofs σ n).length
    · subst e
      rw [coeffAt_writeW_self, hL', List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, hv]; rfl
    · have hj' : j < (ofs σ n).length := by rw [hl] at hj; omega_using [hj, e]
      rw [coeffAt_writeW_ne _ _ (by rw [n_eq]; omega_using [hj', hL]) (by rw [n_eq]; omega_using [hL]) e, h.out j hj', hL',
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hj']
  · rw [hm]
    exact h.fr.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using [hL]) (by omega_using [hL]))

/-! ### A group of 64 coefficients -/

/-- In group `g`, with `rdi` at coefficient `n`. -/
structure Cs (σ : State) (g n : Nat) (s : State) : Prop where
  rdi : s.gpr .rdi = coeffAddr (σ.gpr .rdi) n
  r8 : s.gpr .r8 = 0x0102040810204080
  r9 : s.gpr .r9 = BitVec.ofNat 64 (256 - 64 * g)
  x3 : (s.xmm .xmm3).extractLsb' 0 64 = 0x0101010101010101
  rcx : s.gpr .rcx = BitVec.ofNat 64 (4 - g)

/-- Before group `g`. -/
structure Gr (g : Nat) (σ s : State) : Prop where
  wo : Wo σ (64 * g) s
  cs : Cs σ g (64 * g) s

/-- After `j` times eight coefficients of group `g`. -/
structure Mk (g j : Nat) (σ s : State) : Prop where
  wo : Wo σ (64 * g) s
  cs : Cs σ g (64 * g + 8 * j) s
  rax : ∀ i < 8 * j, (s.gpr .rax).getLsbD (64 - 8 * j + i) = nz σ (64 * g + i)

/-- Before bit `p` of the mask of group `g`. -/
structure Bl (g p : Nat) (σ s : State) : Prop where
  wo : Wo σ (64 * g + p) s
  cs : Cs σ g (64 * g) s
  rax : ∀ i < 64, (s.gpr .rax).getLsbD i = (decide (p ≤ i) && nz σ (64 * g + i))

theorem co_in {σ : State} (hp : wdK.pre σ) {n : Nat} {s : State} (h : Wo σ n s) {i k : Nat} (hi : i + k ≤ 256) :
    InRegions (s.rd ++ s.wr) (coeffAddr (σ.gpr .rdi) i) (4 * k) :=
  ⟨pR (σ.gpr .rdi), by rw [h.rd, hp.1]; simp, Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])⟩

theorem co_get {σ : State} (hp : wdK.pre σ) {n : Nat} {s : State} (h : Wo σ n s) {i : Nat} (hi : i < 256) :
    s.mem.readW (coeffAddr (σ.gpr .rdi) i) 32 = coeffAt σ.mem (σ.gpr .rdi) i :=
  h.fr.readW (coeff_contains _ (by rw [n_eq]; exact hi)) (fun r hr => by rw [List.mem_singleton.mp hr]; exact hp.2.2.1) (by decide)

/-- `bitsBody`, with `X` and `Y` the coefficients. -/
theorem bitsBody_ok {s : State} {X Y : BitVec 128} (hX : s.mem.readW (s.gpr .rdi) 128 = X) (hY : s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 16) 128 = Y)
    (r1 : InRegions (s.rd ++ s.wr) (s.gpr .rdi) 16) (r2 : InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 16) 16) :
    WP isa (.block bitsBody) s fun s' => Keep [.rax, .rdx, .rdi, .r10] s s' ∧ s'.mem = s.mem ∧ s'.xmm .xmm3 = s.xmm .xmm3 ∧
      s'.gpr .rdi = s.gpr .rdi + BitVec.ofNat 64 32 ∧
      s'.gpr .rax = s.gpr .rax >>> 8 ||| (((XBinOp.eval .pand (XBinOp.eval .packsswb (XBinOp.eval .packssdw X Y) (XBinOp.eval .packssdw X Y))
        (s.xmm .xmm3)).extractLsb' 0 64 * s.gpr .r8) >>> 56) <<< 56 ∧
      s'.gpr .r10 = s.gpr .r10 - 1 ∧ s'.zf = some (s.gpr .r10 - 1 == 0) := by
  subst hX hY
  vrund [r1, r2, execImul, execShift, BitVec.ofInt_mul, BitVec.ofInt_toInt, show BitVec.signExtend 64 (32 : BitVec 32) = BitVec.ofNat 64 32 from rfl,
    bitsBody]
  exact ⟨fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, RegUpd.gpr_setXmm, hr, ite_false], rfl, rfl⟩

theorem bits_ok {σ : State} (hp : wdK.pre σ) {g j : Nat} (hg : g < 4) (hj : j < 8) {s : State} (h : Mk g j σ s) :
    WP isa (.block bitsBody) s fun s' => Mk g (j + 1) σ s' ∧ s'.gpr .r10 = s.gpr .r10 - 1 ∧ s'.zf = some (s.gpr .r10 - 1 == 0) := by
  have a1 : s.gpr .rdi + BitVec.ofNat 64 16 = coeffAddr (σ.gpr .rdi) (64 * g + 8 * j + 4) := by rw [h.cs.rdi]; exact coeffAddr_add _ _ 4
  have r1 : InRegions (s.rd ++ s.wr) (s.gpr .rdi) 16 := by rw [h.cs.rdi]; exact co_in hp h.wo (k := 4) (by omega_using [hg, hj])
  have r2 : InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 16) 16 := by rw [a1]; exact co_in hp h.wo (k := 4) (by omega_using [hg, hj])
  have hb := pack_bits (X := s.mem.readW (s.gpr .rdi) 128) (Y := s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 16) 128)
    (O := s.xmm .xmm3) (c := fun k => coeffAt σ.mem (σ.gpr .rdi) (64 * g + 8 * j + k)) (fun k hk => hp.2.2.2.2.co _ (by omega_using [hg, hj, hk]))
    (fun k hk => by rw [h.cs.rdi, dword_readW _ _ hk, coeffAddr_add, co_get hp h.wo (by omega_using [hg, hj, hk])])
    (fun k hk => by rw [a1, dword_readW _ _ hk, coeffAddr_add, co_get hp h.wo (by omega_using [hg, hj, hk]), Nat.add_assoc]) h.cs.x3
  refine WP.mono (bitsBody_ok rfl rfl r1 r2) fun s' ⟨k, hm, hx, hd, ha, h10, hz⟩ => ⟨⟨h.wo.same (k.gpr (by decide)) hm k.2.1 k.2.2,
    ⟨?_, by rw [k.gpr (by decide), h.cs.r8], by rw [k.gpr (by decide), h.cs.r9], by rw [hx, h.cs.x3], by rw [k.gpr (by decide), h.cs.rcx]⟩, fun i hi => ?_⟩, h10, hz⟩
  · rw [hd, h.cs.rdi]; exact coeffAddr_add _ _ 8
  · rw [ha, h.cs.r8, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
    by_cases c : i < 8 * j
    · rw [show 8 + (64 - 8 * (j + 1) + i) = 64 - 8 * j + i by omega_using [hj], h.rax i c, decide_eq_true (show 64 - 8 * (j + 1) + i < 56 by omega_using [c, hj]),
        Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false]
    · rw [BitVec.getLsbD_of_ge _ _ (show 64 ≤ 8 + (64 - 8 * (j + 1) + i) by omega_using [c, hj]), decide_eq_false (show ¬ 64 - 8 * (j + 1) + i < 56 by omega_using [c, hj]),
        decide_eq_true (show 64 - 8 * (j + 1) + i < 64 by omega_using [hi, hj]), Bool.false_or, Bool.not_false, Bool.and_true, Bool.true_and,
        show 64 - 8 * (j + 1) + i - 56 = i - 8 * j by omega_using [c, hj], mask_mul (g := fun k => decide (coeffAt σ.mem (σ.gpr .rdi) (64 * g + 8 * j + k) ≠ 0)) hb (by omega_using [c, hi])]
      show nz σ (64 * g + 8 * j + (i - 8 * j)) = _
      rw [show 64 * g + 8 * j + (i - 8 * j) = 64 * g + i by omega_using [c]]

theorem mk0_ok {σ : State} {g : Nat} {s : State} (h : Gr g σ s) :
    WP isa (.block [.mov32 .r10 (.imm 8)]) s fun s' => Mk g 0 σ s' ∧ s'.gpr .r10 = BitVec.ofNat 64 8 := by
  refine WP.mono (Q := fun (u : State) => GOnly [.r10] s u ∧ u.gpr .r10 = BitVec.ofNat 64 8) (by vrund; gonlyd) fun u ⟨k, h10⟩ => ?_
  exact ⟨⟨h.wo.same (k.keep.gpr (by decide)) k.mem k.keep.2.1 k.keep.2.2, ⟨by rw [k.keep.gpr (by decide)]; exact h.cs.rdi, by rw [k.keep.gpr (by decide), h.cs.r8],
    by rw [k.keep.gpr (by decide), h.cs.r9], by rw [k.xmm, h.cs.x3], by rw [k.keep.gpr (by decide), h.cs.rcx]⟩, fun i hi => absurd hi (Nat.not_lt_zero i)⟩, h10⟩

theorem mask_ok {σ : State} (hp : wdK.pre σ) {g : Nat} (hg : g < 4) {s : State} (h : Mk g 0 σ s ∧ s.gpr .r10 = BitVec.ofNat 64 8) :
    WP isa (.loop (.block bitsBody) .ne) s (Mk g 8 σ) :=
  wp_countdown (cnt := .r10) (by decide) (by decide) (fun j s => Mk g j σ s) (fun j hj _ hu _ => bits_ok hp hg hj hu) (fun _ hu => hu) h.1 h.2

/-- After the test of the mask. -/
structure Tz (g : Nat) (σ s : State) : Prop where
  bl : Bl g 0 σ s
  zf : s.zf = some (s.gpr .rax == 0)

theorem test_ok {σ : State} {g : Nat} {s : State} (h : Mk g 8 σ s) :
    WP isa (.block [.alu .sub .rdi (.imm 256), .alu .test .rax (.reg .rax)]) s (Tz g σ) := by
  refine WP.mono (Q := fun (u : State) => GOnly [.rdi] s u ∧ u.gpr .rdi = s.gpr .rdi - BitVec.ofNat 64 256 ∧ u.zf = some (s.gpr .rax &&& s.gpr .rax == 0))
    (by vrund [show BitVec.signExtend 64 (256 : BitVec 32) = BitVec.ofNat 64 256 from rfl]; gonlyd) fun u ⟨k, hd, hz⟩ => ?_
  refine ⟨⟨h.wo.same (k.keep.gpr (by decide)) k.mem k.keep.2.1 k.keep.2.2, ⟨?_, by rw [k.keep.gpr (by decide), h.cs.r8],
    by rw [k.keep.gpr (by decide), h.cs.r9], by rw [k.xmm, h.cs.x3], by rw [k.keep.gpr (by decide), h.cs.rcx]⟩, fun i hi => ?_⟩, ?_⟩
  · rw [hd, h.cs.rdi, ← coeffAddr_add (σ.gpr .rdi) (64 * g) (8 * 8)]; exact BitVec.add_sub_cancel _ _
  · rw [k.keep.gpr (by decide), decide_eq_true (Nat.zero_le _), Bool.true_and, ← h.rax i hi, show 64 - 8 * 8 + i = i from Nat.zero_add i]
  · rw [hz, BitVec.and_self, k.keep.gpr (by decide)]

theorem ea_co (s : State) : s.ea { base := .rdi, index := some .r11, scale := 4 } = s.gpr .rdi + s.gpr .r11 * 4#64 := by
  simp only [State.ea]; exact BitVec.add_zero _

theorem ea_pred (s : State) : s.ea { base := .rax, disp := -1 } = s.gpr .rax + BitVec.ofInt 64 (-1) := rfl

/-- `offBody`, with `x` the coefficient. -/
theorem offBody_ok {s : State} {x : BitVec 32} (h0 : s.gpr .rax ≠ 0) (hx : s.mem.readW (s.gpr .rdi + (s.gpr .rax).ctz * 4#64) 32 = x)
    (r1 : InRegions (s.rd ++ s.wr) (s.gpr .rdi + (s.gpr .rax).ctz * 4#64) 4) (r2 : InRegions s.wr (s.gpr .rsi) 4) :
    WP isa (.block offBody) s fun s' => Keep [.r11, .rdx, .rsi, .rax] s s' ∧ s'.xmm = s.xmm ∧ s'.gpr .rsi = s.gpr .rsi + 4 ∧
      s'.mem = s.mem.writeW (s.gpr .rsi) (((x.setWidth 64 >>> 14 &&& 256) + s.gpr .r9 - (s.gpr .rax).ctz).setWidth 32) ∧
      s'.gpr .rax = s.gpr .rax &&& (s.gpr .rax + BitVec.ofInt 64 (-1)) ∧
      s'.zf = some (s.gpr .rax &&& (s.gpr .rax + BitVec.ofInt 64 (-1)) == 0) := by
  refine WP.mono (WP.keep [.r11, .rdx, .rsi, .rax] ?_ rfl) fun _ ⟨h, k⟩ => ⟨k, h⟩
  vrund [offBody, execBitScan, ite_eq_right h0, ea_co, ea_pred, r1, r2, hx, execShift, show BitVec.signExtend 64 (4 : BitVec 32) = 4 from rfl,
    show BitVec.signExtend 64 (256 : BitVec 32) = 256 from rfl]

/-- The next bit. -/
theorem Bl.ctz {σ : State} {g p : Nat} {s : State} (h : Bl g p σ s) (h0 : s.gpr .rax ≠ 0) : (s.gpr .rax).ctz.toNat < 64 ∧ p ≤ (s.gpr .rax).ctz.toNat ∧
    nz σ (64 * g + (s.gpr .rax).ctz.toNat) = true ∧ ∀ i, p ≤ i → i < (s.gpr .rax).ctz.toNat → nz σ (64 * g + i) = false := by
  have h1 := BitVec.getLsbD_true_ctz_of_ne_zero h0
  have hl : (s.gpr .rax).ctz.toNat < 64 := BitVec.lt_of_getLsbD h1
  rw [h.rax _ hl, Bool.and_eq_true, decide_eq_true_eq] at h1
  refine ⟨hl, h1.1, h1.2, fun i h2 h3 => ?_⟩
  have := BitVec.getLsbD_false_of_lt_ctz h3
  rwa [h.rax _ (Nat.lt_trans h3 hl), decide_eq_true h2, Bool.true_and] at this

theorem off_ok {σ : State} (hp : wdK.pre σ) {g p : Nat} (hg : g < 4) {s : State} (h : Bl g p σ s) (h0 : s.gpr .rax ≠ 0) :
    WP isa (.block offBody) s fun s' => Bl g ((s.gpr .rax).ctz.toNat + 1) σ s' ∧ s'.zf = some (s'.gpr .rax == 0) := by
  obtain ⟨hl, h1, h2, h3⟩ := h.ctz h0
  have hw : Wo σ (64 * g + (s.gpr .rax).ctz.toNat) s := by
    have := h.wo.skip ((s.gpr .rax).ctz.toNat - p) fun i a b => by
      have := h3 (i - 64 * g) (by omega_using [a]) (by omega_using [a, b, h1])
      rwa [Nat.add_sub_cancel' (by omega_using [a])] at this
    rwa [Nat.add_assoc, Nat.add_sub_cancel' h1] at this
  have e4 : (s.gpr .rax).ctz * 4#64 = BitVec.ofNat 64 (4 * (s.gpr .rax).ctz.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_comm]; rfl
  have hc0 : ∀ {i}, i < 64 → _ := fun {i} hi => clear_low (i := i) h0 hi
  have hr := h.rax
  have ha : s.gpr .rdi + (s.gpr .rax).ctz * 4#64 = coeffAddr (σ.gpr .rdi) (64 * g + (s.gpr .rax).ctz.toNat) := by
    rw [h.cs.rdi, e4]; exact coeffAddr_add _ _ _
  have hL := ofs_len hp (n := 64 * g + (s.gpr .rax).ctz.toNat) (by omega_using [hg, hl])
  refine WP.mono (offBody_ok h0 rfl (by rw [ha]; exact co_in hp h.wo (k := 1) (by omega_using [hg, hl]))
    ⟨⟨σ.gpr .rsi, 244⟩, by rw [h.wo.wr, hp.2.1]; simp, by rw [hw.rsi]; exact Offset.contains_base _ (by omega_using [hL]) (by omega_using [hL])⟩)
    fun s' ⟨k, hx, hs, hm, hax, hz⟩ => ⟨⟨?_, ⟨by rw [k.gpr (by decide), h.cs.rdi], by rw [k.gpr (by decide), h.cs.r8], by rw [k.gpr (by decide), h.cs.r9],
      by rw [hx, h.cs.x3], by rw [k.gpr (by decide), h.cs.rcx]⟩, fun i hi => ?_⟩, by rw [hz, hax]⟩
  · refine hw.next hp (by omega_using [hg, hl]) h2 ?_ hs hm k.2.1 k.2.2
    rw [ha, co_get hp h.wo (by omega_using [hg, hl]), h.cs.r9]
    have hv := (off_val (hp.2.2.2.2.co (64 * g + (s.gpr .rax).ctz.toNat) (by omega_using [hg, hl])) (i := 64 * g + (s.gpr .rax).ctz.toNat) (by omega_using [hg, hl])).1
    have hne : (coeffAt σ.mem (σ.gpr .rdi) (64 * g + (s.gpr .rax).ctz.toNat)).toNat ≠ 0 := fun e => of_decide_eq_true h2 (BitVec.eq_of_toNat_eq e)
    have e : BitVec.ofNat 64 (256 - 64 * g) - (s.gpr .rax).ctz = BitVec.ofNat 64 (256 - (64 * g + (s.gpr .rax).ctz.toNat)) := by
      have t : (s.gpr .rax).ctz = BitVec.ofNat 64 (s.gpr .rax).ctz.toNat :=
        BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
      refine (congrArg (BitVec.ofNat 64 (256 - 64 * g) - ·) t).trans ?_
      rw [Offset.ofNat_sub_ofNat (by omega_using [hg, hl]), Nat.sub_sub]
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg, e, BitVec.toNat_setWidth, hv, Nat.mod_eq_of_lt (by split <;> omega_using [])]
    exact congrArg (256 - (64 * g + (s.gpr .rax).ctz.toNat) + ·) (ite_congr (propext ⟨fun h => h.resolve_right hne, .inl⟩) (fun _ => rfl) fun _ => rfl)
  · rw [hax, hc0 hi, hr i hi]
    by_cases c : p ≤ i
    · rw [decide_eq_true c, Bool.true_and]
      rcases Nat.lt_trichotomy i (s.gpr .rax).ctz.toNat with d | d | d
      · rw [h3 i c d, Bool.false_and, Bool.and_false]
      · rw [decide_eq_false (fun e => e d), decide_eq_false (show ¬ (s.gpr .rax).ctz.toNat + 1 ≤ i by omega_using [d]), Bool.and_false, Bool.false_and]
      · rw [decide_eq_true (Nat.ne_of_gt d), decide_eq_true (show (s.gpr .rax).ctz.toNat + 1 ≤ i from d), Bool.and_true, Bool.true_and]
    · rw [decide_eq_false c, decide_eq_false (show ¬ (s.gpr .rax).ctz.toNat + 1 ≤ i by omega_using [c, h1]), Bool.false_and, Bool.false_and]

/-- With no bit left. -/
theorem Bl.done {σ : State} {g p : Nat} {s : State} (h : Bl g p σ s) (hp : p ≤ 64) (h0 : s.gpr .rax = 0) : Wo σ (64 * (g + 1)) s := by
  have := h.wo.skip (64 - p) fun i a b => by
    have hr := h.rax (i - 64 * g) (by omega_using [a, b, hp])
    rwa [h0, show (0 : BitVec 64).getLsbD (i - 64 * g) = false from BitVec.getLsbD_zero, decide_eq_true (by omega_using [a]), Bool.true_and,
      Nat.add_sub_cancel' (by omega_using [a]), eq_comm] at hr
  rwa [Nat.add_assoc, Nat.add_sub_cancel' hp] at this

/-- After the windows of group `g`. -/
structure Dn (g : Nat) (σ s : State) : Prop where
  wo : Wo σ (64 * (g + 1)) s
  cs : Cs σ g (64 * g) s

theorem ne_of_zf {s : State} {b : Bool} (h : s.zf = some b) : isa.eval .ne s = some (!b) := by
  show s.zf.map (!·) = _
  rw [h]; rfl

theorem offs_ok {σ : State} (hp : wdK.pre σ) {g : Nat} (hg : g < 4) {s : State} (h : Bl g 0 σ s) (h0 : s.gpr .rax ≠ 0) :
    WP isa (.loop (.block offBody) .ne) s (Dn g σ) := by
  refine WP.loop (M := isa) (fun n s => ∃ p ≤ 64, n = 64 - p ∧ Bl g p σ s ∧ s.gpr .rax ≠ 0) ?_ 64 s ⟨0, by decide, rfl, h, h0⟩
  rintro n s ⟨p, hp', rfl, h, h0⟩
  obtain ⟨hl, h1, _⟩ := h.ctz h0
  refine WP.mono (off_ok hp hg h h0) fun s' ⟨h', hz⟩ => ?_
  have e := ne_of_zf hz
  cases c : s'.gpr .rax == 0 <;> rw [c] at e
  · exact .inr ⟨e, 64 - ((s.gpr .rax).ctz.toNat + 1), by omega_using [hl, h1], _, hl, rfl, h', beq_eq_false_iff_ne.mp c⟩
  · exact .inl ⟨e, h'.done hl (beq_iff_eq.mp c), h'.cs⟩

theorem ite_ok {σ : State} (hp : wdK.pre σ) {g : Nat} (hg : g < 4) {s : State} (h : Tz g σ s) :
    WP isa (.ite .e (.block []) (.loop (.block offBody) .ne)) s (Dn g σ) :=
  WP.ite _ h.zf (fun c => WP.block_nil ⟨h.bl.done (by decide) (beq_iff_eq.mp c), h.bl.cs⟩) fun c => offs_ok hp hg h.bl (beq_eq_false_iff_ne.mp c)

theorem gend_ok {σ : State} {g : Nat} (hg : g < 4) {s : State} (h : Dn g σ s) :
    WP isa (.block [.alu .add .rdi (.imm 256), .alu .sub .r9 (.imm 64), .alu .sub .rcx (.imm 1)]) s fun s' => Gr (g + 1) σ s' ∧
      s'.gpr .rcx = BitVec.ofNat 64 (4 - g) - 1 ∧ s'.zf = some (BitVec.ofNat 64 (4 - g) - 1 == 0) := by
  refine WP.mono (Q := fun (u : State) => GOnly [.rdi, .r9, .rcx] s u ∧ u.gpr .rdi = s.gpr .rdi + BitVec.ofNat 64 256 ∧
      u.gpr .r9 = s.gpr .r9 - BitVec.ofNat 64 64 ∧ u.gpr .rcx = s.gpr .rcx - 1 ∧ u.zf = some (s.gpr .rcx - 1 == 0))
    (by vrund [show BitVec.signExtend 64 (256 : BitVec 32) = BitVec.ofNat 64 256 from rfl, show BitVec.signExtend 64 (64 : BitVec 32) = BitVec.ofNat 64 64 from rfl]; gonlyd)
    fun u ⟨k, hd, h9, hc, hz⟩ => ?_
  rw [h.cs.rcx] at hc hz
  refine ⟨⟨h.wo.same (k.keep.gpr (by decide)) k.mem k.keep.2.1 k.keep.2.2, ⟨?_, by rw [k.keep.gpr (by decide), h.cs.r8], ?_, by rw [k.xmm, h.cs.x3], ?_⟩⟩, hc, hz⟩
  · rw [hd, h.cs.rdi]; exact coeffAddr_add _ _ 64
  · rw [h9, h.cs.r9, Offset.ofNat_sub_ofNat (by omega_using [hg]), Nat.sub_sub]; rfl
  · rw [hc, ofNat64_pred (by omega_using [hg]) (by omega_using []), Nat.sub_sub]

theorem group_ok {σ : State} (hp : wdK.pre σ) {g : Nat} (hg : g < 4) {s : State} (h : Gr g σ s) :
    WP isa winGroup s fun s' => Gr (g + 1) σ s' ∧ s'.gpr .rcx = s.gpr .rcx - 1 ∧ s'.zf = some (s.gpr .rcx - 1 == 0) := by
  rw [h.cs.rcx]
  exact WP.seq (WP.mono (mk0_ok h) fun _ h1 => WP.seq (WP.mono (mask_ok hp hg h1) fun _ h2 => WP.seq (WP.mono (test_ok h2) fun _ h3 =>
    WP.seq (WP.mono (ite_ok hp hg h3) fun _ h4 => gend_ok hg h4))))

theorem wdInit_ok {s : State} : WP isa (.block [.movImm64 .r8 0x0101010101010101, .xop (.movq .xmm3 .r8), .movImm64 .r8 0x0102040810204080,
    .mov32 .r9 (.imm 256), .mov32 .rcx (.imm 4)]) s fun s' => Gr 0 s s' ∧ s'.gpr .rcx = BitVec.ofNat 64 4 := by
  refine WP.mono (Q := fun (u : State) => Keep [.r8, .r9, .rcx] s u ∧ u.mem = s.mem ∧ u.gpr .r8 = 0x0102040810204080 ∧ u.gpr .r9 = BitVec.ofNat 64 256 ∧
      u.gpr .rcx = BitVec.ofNat 64 4 ∧ (u.xmm .xmm3).extractLsb' 0 64 = 0x0101010101010101) ?_ fun u ⟨k, hm, h8, h9, hc, hx⟩ => ?_
  · vrund
    refine ⟨fun r hr => ?_, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setXmm, hr, ite_false]
  · exact ⟨⟨⟨by rw [k.gpr (by decide)]; exact (add_ofNat_zero _).symm, fun k hk => absurd hk (Nat.not_lt_zero k), by rw [hm]; exact Frame.refl _ _, k.2.1, k.2.2⟩,
      ⟨by rw [k.gpr (by decide)]; exact (add_ofNat_zero _).symm, h8, h9, hx, hc⟩⟩, hc⟩

theorem windows_correct (s : State) (hs : wdK.pre s) : ∃ t s', Exec isa windows s t s' ∧ abiPreserved s s' ∧ wdK.post s s' := by
  have hW : WP isa windows s fun s' => wdK.post s s' ∧ Frame [⟨s.gpr .rsi, 244⟩] s.mem s'.mem :=
    WP.seq (WP.mono wdInit_ok fun u ⟨h, hc⟩ => wp_countdown (cnt := .rcx) (by decide) (by decide) (fun i u => Gr i s u)
      (fun i hi u hu _ => group_ok hs hi hu) (fun u hu => ⟨hu.wo.out, hu.wo.fr⟩) h hc)
  obtain ⟨tr, s', he, ⟨hP, hf⟩, hk⟩ := WP.keep [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] hW (writesOnly_of (by decide +kernel))
  exact ⟨tr, s', he, abiPreserved_of_ctl (by decide +kernel) he (gprPreserved_of hk (by decide) hf (by simpa using hs.2.2.2.1)), hP⟩

/-! ### Constant time -/

theorem co_pub {σ₁ σ₂ : State} (h : wdK.pub σ₁ σ₂) : ∀ i < 256, coeffAt σ₁.mem (σ₁.gpr .rdi) i = coeffAt σ₂.mem (σ₂.gpr .rdi) i := by
  have hb := h.2.2
  rw [Spec.MlDsa.leakBytes, Spec.MlDsa.leakBytes, Spec.Sha3.bytesAt, Spec.Sha3.bytesAt, List.map_map, List.map_map] at hb
  rw [← h.1] at hb
  have hb := List.map_inj_left.mp hb
  intro i hi
  rw [coeffAt_eq, coeffAt_eq, ← h.1]
  refine congrArg _ (Mem.read_congr (n := 4) fun k hk => ?_)
  rw [coeffAddr, Offset.add_add]
  exact BitVec.eq_of_toNat_eq (hb (4 * i + k) (List.mem_range.mpr (by omega_using [hi, hk])))

theorem ofs_pub {σ₁ σ₂ : State} (h : wdK.pub σ₁ σ₂) : ∀ i ≤ 256, ofs σ₁ i = ofs σ₂ i
  | 0, _ => rfl
  | i + 1, hi => by rw [ofs, ofs, winOffs, winOffs, co_pub h i hi]; exact congrArg (· ++ _) (ofs_pub h i (Nat.le_of_lt hi))

/-- States of two runs in which `I` holds. -/
abbrev RW (I : State → State → Prop) : State → State → Prop := Rel2 wdK.pre wdK.pub I

theorem Bl.pub {σ₁ σ₂ x y : State} {g p : Nat} (hg : g < 4) (hp : p ≤ 64) (h : wdK.pub σ₁ σ₂) (h₁ : Bl g p σ₁ x) (h₂ : Bl g p σ₂ y) :
    x.gpr .rax = y.gpr .rax ∧ x.gpr .rdi = y.gpr .rdi ∧ x.gpr .rsi = y.gpr .rsi := by
  refine ⟨BitVec.eq_of_getLsbD_eq fun i hi => ?_, by rw [h₁.cs.rdi, h₂.cs.rdi, h.1], by rw [h₁.wo.rsi, h₂.wo.rsi, h.2.1, ofs_pub h _ (by omega_using [hg, hp])]⟩
  rw [h₁.rax i hi, h₂.rax i hi, nz, nz, co_pub h _ (by omega_using [hg, hi])]

theorem nil_eq {x y : State} : ∀ r ∈ ([] : List Reg), x.gpr r = y.gpr r := fun _ h => absurd h List.not_mem_nil

theorem offs_ct {g : Nat} (hg : g < 4) : RelCT isa (RW fun σ s => Bl g 0 σ s ∧ s.gpr .rax ≠ 0) (.loop (.block offBody) .ne) (RW (Dn g)) := by
  refine RelCT.mono (RelCT.loop (M := isa) (Q := RW (Dn g)) (fun n x y => ∃ p ≤ 64, n = 64 - p ∧ RW (fun σ s => Bl g p σ s ∧ s.gpr .rax ≠ 0) x y)
    (fun n => ?_) 64) (fun x y h => ⟨0, by decide, rfl, h⟩) fun _ _ h => h
  intro s₁ s₂ t₁ t₂ s₁' s₂' ⟨p, hp', hn, hr⟩ e₁ e₂
  have ht := (taintRel [.rax, .rdi, .rsi] (P := RW fun σ s => Bl g p σ s ∧ s.gpr .rax ≠ 0) (c := .block offBody) (fun x y ⟨σ₁, σ₂, _, _, q, h₁, h₂⟩ r hr => by
    obtain ⟨a, b, c⟩ := Bl.pub hg hp' q h₁.1 h₂.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> with_reducible assumption) (by taint_decide)) _ _ _ _ _ _ hr e₁ e₂
  obtain ⟨σ₁, σ₂, p₁, p₂, q, ⟨h₁, n₁⟩, h₂, n₂⟩ := hr
  obtain ⟨ea, _, _⟩ := Bl.pub hg hp' q h₁ h₂
  obtain ⟨hl, hle, _⟩ := h₁.ctz n₁
  obtain ⟨_, u₁, f₁, g₁, z₁⟩ := off_ok p₁ hg h₁ n₁
  obtain ⟨_, u₂, f₂, g₂, z₂⟩ := off_ok p₂ hg h₂ n₂
  obtain ⟨-, rfl⟩ := Exec.det e₁ f₁
  obtain ⟨-, rfl⟩ := Exec.det e₂ f₂
  rw [← ea] at g₂
  obtain ⟨ea', _, _⟩ := Bl.pub hg hl q g₁ g₂
  have w₁ := ne_of_zf z₁
  have w₂ := ne_of_zf z₂
  rw [← ea'] at w₂
  refine ⟨ht.1, w₁.trans w₂.symm, fun hc => ?_, fun hc => ?_⟩
  · rw [w₁, Option.some.injEq, Bool.not_eq_false', beq_iff_eq] at hc
    exact ⟨σ₁, σ₂, p₁, p₂, q, ⟨g₁.done hl hc, g₁.cs⟩, g₂.done hl (ea' ▸ hc), g₂.cs⟩
  · rw [w₁, Option.some.injEq, Bool.not_eq_true', beq_eq_false_iff_ne] at hc
    exact ⟨64 - ((s₁.gpr .rax).ctz.toNat + 1), by omega_using [hl, hle, hn], _, hl, rfl, σ₁, σ₂, p₁, p₂, q, ⟨g₁, hc⟩, g₂, ea' ▸ hc⟩

theorem group_ct {g : Nat} (hg : g < 4) : RelCT isa (RW (Gr g)) winGroup fun _ _ => True := by
  refine RelCT.seq (relInv (I' := fun σ s => Mk g 0 σ s ∧ s.gpr .r10 = BitVec.ofNat 64 8) (fun _ _ _ h => mk0_ok h) (taintRel [] (fun _ _ _ => nil_eq) (by taint_decide)))
    (RelCT.seq (relInv (I' := Mk g 8) (fun _ _ hp h => mask_ok hp hg h) (taintRel [.rdi, .r10] (fun x y ⟨σ₁, σ₂, _, _, q, h₁, h₂⟩ r hr => ?_) (by taint_decide)))
    (RelCT.seq (relInv (I' := Tz g) (fun _ _ _ h => test_ok h) (taintRel [] (fun _ _ _ => nil_eq) (by taint_decide)))
    (RelCT.seq (R := RW (Dn g)) (RelCT.ite (fun x y ⟨σ₁, σ₂, _, _, q, h₁, h₂⟩ => ?_) ?_ ?_) (taintRel [] (fun _ _ _ => nil_eq) (by taint_decide)))))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [h₁.1.cs.rdi, h₂.1.cs.rdi, q.1]
    · rw [h₁.2, h₂.2]
  · show x.zf = y.zf
    rw [h₁.zf, h₂.zf, (Bl.pub hg (by decide) q h₁.bl h₂.bl).1]
  · intro s₁ s₂ t₁ t₂ s₁' s₂' ⟨⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩, hc⟩ e₁ e₂
    have ht := (taintRel [] (P := fun _ _ => True) (c := .block []) (fun _ _ _ => nil_eq) (by taint_decide)) _ _ _ _ _ _ trivial e₁ e₂
    have hc : s₁.zf = some true := hc
    rw [h₁.zf, Option.some.injEq, beq_iff_eq] at hc
    have hc' := (Bl.pub hg (by decide) q h₁.bl h₂.bl).1.symm.trans hc
    obtain ⟨_, u₁, f₁, g₁⟩ := WP.block_nil (M := isa) (Q := Dn g σ₁) ⟨h₁.bl.done (by decide) hc, h₁.bl.cs⟩
    obtain ⟨_, u₂, f₂, g₂⟩ := WP.block_nil (M := isa) (Q := Dn g σ₂) ⟨h₂.bl.done (by decide) hc', h₂.bl.cs⟩
    obtain ⟨-, rfl⟩ := Exec.det e₁ f₁
    obtain ⟨-, rfl⟩ := Exec.det e₂ f₂
    exact ⟨ht.1, σ₁, σ₂, p₁, p₂, q, g₁, g₂⟩
  · refine RelCT.mono (offs_ct hg) (fun x y ⟨⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩, hc⟩ => ?_) fun _ _ h => h
    have hc : x.zf = some false := hc
    rw [h₁.zf, Option.some.injEq, beq_eq_false_iff_ne] at hc
    exact ⟨σ₁, σ₂, p₁, p₂, q, ⟨h₁.bl, hc⟩, h₂.bl, (Bl.pub hg (by decide) q h₁.bl h₂.bl).1 ▸ hc⟩

theorem windows_ct : ConstantTime isa wdK.pre wdK.pub windows := by
  refine relStart (Q := fun _ _ => True) (RelCT.seq (relInv (I' := fun σ s => Gr 0 σ s ∧ s.gpr .rcx = BitVec.ofNat 64 4)
    (fun σ s _ h => by rw [h]; exact wdInit_ok) (taintRel [] (fun _ _ _ => nil_eq) (by taint_decide)))
    (RelCT.mono (relCount (by decide) (by decide) Gr (fun i hi σ s hp h => group_ok hp hi h) fun i hi => ?_) (fun _ _ h => h) fun _ _ _ => trivial))
  exact RelCT.mono (group_ct hi) (fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ => ⟨σ₁, σ₂, p₁, p₂, q, h₁.1, h₂.1⟩) fun _ _ h => h

/-- A state that satisfies the preconditions. -/
def wsat (n : Nat) (m : Nat) : State where
  gpr r := match r with | .rdi => 0x1000 | .rsi => 0x2000 | .rsp => 0x8000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := fun _ => 0
  rd := [⟨0x1000, n⟩]
  wr := [⟨0x2000, m⟩]

theorem windows_verified : Verified X86_64.target windows (windowsContract X86_64.abi) :=
  Verified.of_correct windows_correct windows_ct {
    pre := by sig_implies_pre [windowsContract, windowsSig, wdK, X86_64.abi, X86_64.argRegs]
    post := by sig_implies_post [windowsContract, windowsSig, wdK, X86_64.abi, X86_64.argRegs]
    pub := by sig_implies_pub [windowsContract, windowsSig, wdK, X86_64.abi, X86_64.argRegs]
    sat := by
      refine ⟨wsat 1024 244, ?_⟩
      sig_pre [windowsContract, windowsSig, wdK, X86_64.abi, X86_64.argRegs]
      and_intros
      all_goals first
        | rfl
        | exact Region.disjoint_of_sep (by decide)
        | exact ⟨fun i _ => .inl (by rw [coeffAt_zero]; rfl),
            by rw [show (fun i => (coeffAt (fun _ => 0) 0x1000 i).toNat) = fun _ => 0 from funext fun i => by rw [coeffAt_zero]; rfl, winOffs_zero]; decide⟩
        | decide }

/-! ## `vg_mldsa_small_table{2,4}` -/

theorem spr_ok (n : Nat) (hn : n ≤ 63 ∧ 1 ≤ n) {m : Reg} (hm : m ≠ .rax ∧ m ≠ .rdx) (s : State) : WP isa (.block (spr n m)) s fun s' =>
    s'.gpr .rax = (s.gpr .rax ||| s.gpr .rax <<< n) &&& s.gpr m ∧ GOnly [.rax, .rdx] s s' := by
  simp only [spr]
  vrund [execShift, hn.1, hn.2, hm.1, hm.2]
  gonlyd

/-- The load of a group of bytes. -/
theorem bits2_ok (s : State) (hr : InRegions (s.rd ++ s.wr) (s.gpr .rdi) 3) : WP isa (.block (bits 2)) s fun s' =>
    (s'.gpr .rax).toNat = num s.mem (s.gpr .rdi) 3 ∧ s'.gpr .rdi = s.gpr .rdi + 3 ∧ GOnly [.rax, .rdx, .rdi] s s' := by
  have r1 : InRegions (s.rd ++ s.wr) (s.gpr .rdi) 2 := by
    obtain ⟨r, h, h'⟩ := hr; exact ⟨r, h, by have := contains_off h' (k := 0) (n := 2) (by decide); rwa [add_ofNat_zero] at this⟩
  have r2 : InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 2) 1 := by
    obtain ⟨r, h, h'⟩ := hr; exact ⟨r, h, contains_off h' (k := 2) (n := 1) (by decide)⟩
  simp only [bits, beq_self_eq_true, Bool.cond_true]
  vrund [r1, r2, execShift, State.load16, State.load8]
  refine ⟨?_, rfl, by gonlyd⟩
  rw [num3, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)),
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_right (BitVec.isLt _) (by decide)) (by decide : 2 ^ 8 * 2 ^ 16 < 2 ^ 64)),
    ← Nat.shiftLeft_eq, Nat.or_comm,
    ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _), Nat.shiftLeft_eq, Nat.add_comm, Nat.mul_comm]
  rfl

theorem bits4_ok (s : State) (hr : InRegions (s.rd ++ s.wr) (s.gpr .rdi) 4) : WP isa (.block (bits 4)) s fun s' =>
    (s'.gpr .rax).toNat = num s.mem (s.gpr .rdi) 4 ∧ s'.gpr .rdi = s.gpr .rdi + 4 ∧ GOnly [.rax, .rdx, .rdi] s s' := by
  rw [show bits 4 = [.mov32 .rax (.mem (at_ .rdi 0)), .alu .add .rdi (.imm 4)] from rfl]
  vrund [hr]
  refine ⟨?_, rfl, by gonlyd⟩
  rw [num4, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
  rfl

/-- The constants of `smallTable η`. -/
structure Cts (η : Nat) (s : State) : Prop where
  r8 : s.gpr .r8 = bif η == 2 then 0x00000fff00000fff else 0x0000ffff0000ffff
  r9 : s.gpr .r9 = bif η == 2 then 0x003f003f003f003f else 0x00ff00ff00ff00ff
  r10 : s.gpr .r10 = bif η == 2 then 0x0707070707070707 else 0x0f0f0f0f0f0f0f0f
  r11 : s.gpr .r11 = bif η == 2 then 0x0303030303030303 else 0x0707070707070707

/-- The bits of eight coefficients, each in a byte. -/
abbrev spread (η : Nat) : List Instr :=
  bits η ++ (bif η == 2 then spr 20 .r8 ++ spr 10 .r9 ++ spr 5 .r10 else spr 16 .r8 ++ spr 8 .r9 ++ spr 4 .r10)

/-- Only the registers `rs` change. -/
def KM (rs : List Reg) (s s' : State) : Prop := Keep rs s s' ∧ s'.mem = s.mem

theorem KM.step {rs rs' : List Reg} {s₁ s₂ s₃ : State} (h : KM rs s₁ s₂) (h' : KM rs' s₂ s₃) (hs : ∀ r ∈ rs', r ∈ rs) : KM rs s₁ s₃ :=
  ⟨(h.1.trans h'.1).mono fun r hr => (List.mem_append.mp hr).elim id (hs r), h'.2.trans h.2⟩

theorem spread_ok {η : Nat} (hη : η = 2 ∨ η = 4) {s : State} (hc : Cts η s) (hr : InRegions (s.rd ++ s.wr) (s.gpr .rdi) (dd η)) :
    WP isa (.block (spread η)) s fun s' => KM [.rax, .rdx, .rdi] s s' ∧ s'.gpr .rdi = s.gpr .rdi + BitVec.ofNat 64 (dd η) ∧
      ∀ k < 8, ((s'.gpr .rax).extractLsb' (8 * k) 8).toNat = num s.mem (s.gpr .rdi) (dd η) / 2 ^ (dd η * k) % 2 ^ dd η := by
  have step {n : Nat} {m : Reg} {M : BitVec 64} {p p' : Nat → Bool} {f f' : Nat → Nat} (hn : n ≤ 63 ∧ 1 ≤ n) (hm : m ∉ [Reg.rax, .rdx, .rdi])
      (hM : s.gpr m = M) (hc : sprOk n M p p' f f' = true) {u : State} {x : BitVec 64} (g : KM [.rax, .rdx, .rdi] s u)
      (hb : Bits p f (u.gpr .rax) x) : WP isa (.block (spr n m)) u fun v => KM [.rax, .rdx, .rdi] s v ∧ v.gpr .rdi = u.gpr .rdi ∧ Bits p' f' (v.gpr .rax) x :=
    WP.mono (spr_ok n hn ⟨fun e => hm (by simp [e]), fun e => hm (by simp [e])⟩ u) fun v ⟨h, k⟩ => ⟨g.step ⟨k.keep, k.mem⟩ (by decide), k.keep.gpr (by decide), by
      rw [h, g.1.gpr hm, hM]; exact spr_bits hb hc⟩
  rcases hη with rfl | rfl
  · rw [show spread 2 = bits 2 ++ (spr 20 .r8 ++ (spr 10 .r9 ++ spr 5 .r10)) from rfl, WP.block_append_iff]
    refine WP.mono (bits2_ok s hr) fun u ⟨h1, h2, g⟩ => ?_
    have g : KM [.rax, .rdx, .rdi] s u := ⟨g.keep, g.mem⟩
    rw [WP.block_append_iff]
    refine WP.mono (step (by decide) (by decide) hc.r8 (p' := fp 3 32) (f' := ff 3 32) (by decide) g (bits_start (d := 3) (by rw [h1]; exact num_lt _ _ _))) fun v ⟨g, h3, b⟩ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (step (by decide) (by decide) hc.r9 (p' := fp 3 16) (f' := ff 3 16) (by decide) g b) fun w ⟨g, h4, b⟩ => ?_
    refine WP.mono (step (by decide) (by decide) hc.r10 (p' := fp 3 8) (f' := ff 3 8) (by decide) g b) fun x ⟨g, h5, b⟩ => ⟨g, by rw [h5, h4, h3, h2]; rfl, fun k hk => ?_⟩
    rw [fp_byte (by decide) b hk, h1]; rfl
  · rw [show spread 4 = bits 4 ++ (spr 16 .r8 ++ (spr 8 .r9 ++ spr 4 .r10)) from rfl, WP.block_append_iff]
    refine WP.mono (bits4_ok s hr) fun u ⟨h1, h2, g⟩ => ?_
    have g : KM [.rax, .rdx, .rdi] s u := ⟨g.keep, g.mem⟩
    rw [WP.block_append_iff]
    refine WP.mono (step (by decide) (by decide) hc.r8 (p' := fp 4 32) (f' := ff 4 32) (by decide) g (bits_start (d := 4) (by rw [h1]; exact num_lt _ _ _))) fun v ⟨g, h3, b⟩ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (step (by decide) (by decide) hc.r9 (p' := fp 4 16) (f' := ff 4 16) (by decide) g b) fun w ⟨g, h4, b⟩ => ?_
    refine WP.mono (step (by decide) (by decide) hc.r10 (p' := fp 4 8) (f' := ff 4 8) (by decide) g b) fun x ⟨g, h5, b⟩ => ⟨g, by rw [h5, h4, h3, h2]; rfl, fun k hk => ?_⟩
    rw [fp_byte (by decide) b hk, h1]; rfl

/-! ### The stores -/

theorem store_ok {s : State} (hr : ∀ o ∈ [0, 256, 512, 768], InRegions s.wr (s.gpr .rsi + BitVec.ofNat 64 o) 8) :
    WP isa (.block [.store (at_ .rsi 0) .rax, .store (at_ .rsi 256) .rdx, .store (at_ .rsi 512) .rax, .store (at_ .rsi 768) .rdx]) s fun s' =>
      s'.gpr = s.gpr ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.mem = put4 s.mem (s.gpr .rsi) (s.gpr .rax) (s.gpr .rdx) := by
  have h0 := hr 0 (by decide); have h1 := hr 256 (by decide); have h2 := hr 512 (by decide); have h3 := hr 768 (by decide)
  rw [add_ofNat_zero] at h0
  vrund [h0, h1, h2, h3]
  rfl

/-! ### The loop -/

/-- `smallTable η`. -/
def stK (η : Nat) : Contract isa where
  pre s := s.rd = [⟨s.gpr .rdi, 32 * dd η⟩] ∧ s.wr = [⟨s.gpr .rsi, 1024⟩] ∧ Region.Disjoint ⟨s.gpr .rdi, 32 * dd η⟩ ⟨s.gpr .rsi, 1024⟩ ∧
    (retR s).Disjoint ⟨s.gpr .rsi, 1024⟩
  post s s' := TableOf 1024 s'.mem (s.gpr .rsi) (tabB η) fun i => (Spec.MlDsa.bitUnpack (Spec.Sha3.bytesAt s.mem (s.gpr .rdi) (32 * dd η)) η η)[i]!
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi

/-- Before group `g`. -/
structure St (η : Nat) (g : Nat) (σ s : State) : Prop where
  rdi : s.gpr .rdi = σ.gpr .rdi + BitVec.ofNat 64 (dd η * g)
  rsi : s.gpr .rsi = σ.gpr .rsi + BitVec.ofNat 64 (8 * g)
  cts : Cts η s
  out : ∀ i < 1024, i % 256 < 8 * g → ((s.mem (σ.gpr .rsi + BitVec.ofNat 64 i)).toNat : Int) = tv η σ.mem (σ.gpr .rdi) i
  fr : Frame [⟨σ.gpr .rsi, 1024⟩] σ.mem s.mem
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr

theorem st_ok {η : Nat} (hη : η = 2 ∨ η = 4) {σ : State} (hp : (stK η).pre σ) {g : Nat} (hg : g < 32) {s : State} (h : St η g σ s) :
    WP isa (.block (tabBody η)) s fun s' => St η (g + 1) σ s' ∧ s'.gpr .rcx = s.gpr .rcx - 1 ∧ s'.zf = some (s.gpr .rcx - 1 == 0) := by
  obtain ⟨hrd, hwr, d1, d2⟩ := hp
  have hdg : dd η * g + dd η ≤ 32 * dd η := by rw [← Nat.mul_succ, Nat.mul_comm]; exact Nat.mul_le_mul_right _ hg
  have hd := tabB_cases hη
  have hd4 : dd η ≤ 4 := by omega_using [hd]
  have hc1 : Region.Contains ⟨σ.gpr .rdi, 32 * dd η⟩ (s.gpr .rdi) (dd η) := by
    rw [h.rdi]; exact Offset.contains_base _ hdg (by omega_using [hdg, hd4])
  have hx : num s.mem (s.gpr .rdi) (dd η) = num σ.mem (s.gpr .rdi) (dd η) := by
    rw [num_read, num_read, h.fr.read hc1 (fun r hr => by rw [List.mem_singleton.mp hr]; exact d1) (by omega_using [hd4])]
  rw [show tabBody η = spread η ++ (([.mov .rdx (.reg .r10), .alu .sub .rdx (.reg .rax), .alu .add .rax (.reg .r11)] : List Instr) ++
    (([.store (at_ .rsi 0) .rax, .store (at_ .rsi 256) .rdx, .store (at_ .rsi 512) .rax, .store (at_ .rsi 768) .rdx] : List Instr) ++
      ([.alu .add .rsi (.imm 8), .alu .sub .rcx (.imm 1)] : List Instr))) from rfl, WP.block_append_iff]
  refine WP.mono (spread_ok hη h.cts ⟨_, by rw [h.rd, hrd]; simp, hc1⟩) fun u ⟨k1, i1, b1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (Q := fun (v : State) => KM [.rax, .rdx] u v ∧ v.gpr .rax = u.gpr .rax + u.gpr .r11 ∧ v.gpr .rdx = u.gpr .r10 - u.gpr .rax) ?_
    fun v ⟨k2, a2, d2⟩ => ?_
  · refine WP.mono (Q := fun (v : State) => GOnly [.rax, .rdx] u v ∧ v.gpr .rax = u.gpr .rax + u.gpr .r11 ∧ v.gpr .rdx = u.gpr .r10 - u.gpr .rax)
      (by vrund; gonlyd) fun v ⟨k, h⟩ => ⟨⟨k.keep, k.mem⟩, h⟩
  have k2' := k2
  have k2 := k1.step k2 (by decide)
  have es : v.gpr .rsi = σ.gpr .rsi + BitVec.ofNat 64 (8 * g) := by rw [k2.1.gpr (by decide), h.rsi]
  rw [WP.block_append_iff]
  refine WP.mono (store_ok fun o ho => ⟨⟨σ.gpr .rsi, 1024⟩, by rw [k2.1.2.2, h.wr, hwr]; simp, by
    have : o ≤ 768 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; omega_using [ho]
    rw [es, Offset.add_add]; exact Offset.contains_base _ (by omega_using [this, hg]) (by omega_using [this, hg])⟩) fun w ⟨g3, r3, w3, m3⟩ => ?_
  refine WP.mono (Q := fun (x : State) => GOnly [.rsi, .rcx] w x ∧ x.gpr .rsi = w.gpr .rsi + BitVec.ofNat 64 8 ∧ x.gpr .rcx = w.gpr .rcx - 1 ∧
      x.zf = some (w.gpr .rcx - 1 == 0)) (by vrund [show BitVec.signExtend 64 (8 : BitVec 32) = BitVec.ofNat 64 8 from rfl]; gonlyd) fun x ⟨k4, i4, c4, z4⟩ => ?_
  have hk : ∀ r ∉ [Reg.rax, .rdx, .rdi, .rsi, .rcx], x.gpr r = s.gpr r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [k4.keep.gpr (by simp [hr]), g3, k2.1.gpr (by simp [hr])]
  have ec : w.gpr .rcx = s.gpr .rcx := by rw [g3, k2.1.gpr (by decide)]
  refine ⟨⟨?_, ?_, ?_, fun i hi hj => ?_, ?_, ?_, ?_⟩, by rw [c4, ec], by rw [z4, ec]⟩
  · rw [k4.keep.gpr (by decide), g3, k2'.1.gpr (by decide), i1, h.rdi, Offset.add_add, Nat.mul_succ]
  · rw [i4, g3, es, Offset.add_add, Nat.mul_succ]
  · exact ⟨by rw [hk _ (by decide), h.cts.r8], by rw [hk _ (by decide), h.cts.r9], by rw [hk _ (by decide), h.cts.r10], by rw [hk _ (by decide), h.cts.r11]⟩
  · have hct : Cts η u := ⟨by rw [k1.1.gpr (by decide), h.cts.r8], by rw [k1.1.gpr (by decide), h.cts.r9], by rw [k1.1.gpr (by decide), h.cts.r10],
      by rw [k1.1.gpr (by decide), h.cts.r11]⟩
    rw [k4.mem, m3, es, k2.2, a2, d2]
    exact table_next hη hg hct.r11 hct.r10 (by rw [← h.rdi, ← hx]; exact b1) h.out i hi hj
  · rw [k4.mem, m3, es, k2.2]; exact put4_frame hg h.fr _ _
  · rw [k4.keep.2.1, r3, k2.1.2.1, h.rd]
  · rw [k4.keep.2.2, w3, k2.1.2.2, h.wr]

theorem stInit_ok {η : Nat} (hη : η = 2 ∨ η = 4) {s : State} :
    WP isa (.block ((bif η == 2 then [.movImm64 .r8 0x00000fff00000fff, .movImm64 .r9 0x003f003f003f003f, .movImm64 .r10 0x0707070707070707,
        .movImm64 .r11 0x0303030303030303]
      else [.movImm64 .r8 0x0000ffff0000ffff, .movImm64 .r9 0x00ff00ff00ff00ff, .movImm64 .r10 0x0f0f0f0f0f0f0f0f,
        .movImm64 .r11 0x0707070707070707]) ++ ([.mov32 .rcx (.imm 32)] : List Instr))) s fun s' => St η 0 s s' ∧ s'.gpr .rcx = BitVec.ofNat 64 32 := by
  refine WP.mono (Q := fun (u : State) => GOnly [.r8, .r9, .r10, .r11, .rcx] s u ∧ Cts η u ∧ u.gpr .rcx = BitVec.ofNat 64 32) ?_ fun u ⟨g, hc, h⟩ => ?_
  · rcases hη with rfl | rfl
    · simp only [beq_self_eq_true, Bool.cond_true, List.cons_append, List.nil_append]
      vrund
      exact ⟨by gonlyd, rfl, rfl, rfl, rfl⟩
    · rw [show ((4 : Nat) == 2) = false from rfl]
      simp only [Bool.cond_false, List.cons_append, List.nil_append]
      vrund
      exact ⟨by gonlyd, rfl, rfl, rfl, rfl⟩
  · exact ⟨⟨by rw [g.keep.gpr (by decide)]; exact (add_ofNat_zero _).symm, by rw [g.keep.gpr (by decide)]; exact (add_ofNat_zero _).symm, hc,
      fun i _ h => absurd h (Nat.not_lt_zero _), by rw [g.mem]; exact Frame.refl _ _, g.keep.2.1, g.keep.2.2⟩, h⟩

theorem smallTable_correct {η : Nat} (hη : η = 2 ∨ η = 4) (s : State) (hs : (stK η).pre s) :
    ∃ t s', Exec isa (smallTable η) s t s' ∧ abiPreserved s s' ∧ (stK η).post s s' := by
  have hW : WP isa (smallTable η) s fun s' => (stK η).post s s' ∧ Frame [⟨s.gpr .rsi, 1024⟩] s.mem s'.mem :=
    WP.seq (WP.mono (stInit_ok hη) fun u ⟨h, hc⟩ => wp_countdown (cnt := .rcx) (by decide) (by decide) (fun i u => St η i s u)
      (fun i hi u hu _ => st_ok hη hs hi hu) (fun u hu => ⟨fun i hi => hu.out i hi (Nat.mod_lt _ (by decide)), hu.fr⟩) h hc)
  obtain ⟨tr, s', he, ⟨hP, hf⟩, hk⟩ := WP.keep [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] hW (writesOnly_of (by rcases hη with rfl | rfl <;> decide +kernel))
  exact ⟨tr, s', he, abiPreserved_of_ctl (by rcases hη with rfl | rfl <;> decide +kernel) he
    (gprPreserved_of hk (by decide) hf (by simpa using hs.2.2.2)), hP⟩

theorem st_agree (η : Nat) (s₁ s₂ : State) (_ : (stK η).pre s₁) (_ : (stK η).pre s₂) (hp : (stK η).pub s₁ s₂) :
    X86_64.Taint.Agree (X86_64.Taint.ofRegs [.rdi, .rsi]) s₁ s₂ :=
  X86_64.Taint.agree_ofRegs fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hp.1
    · exact hp.2

theorem smallTable_ct {η : Nat} (hη : η = 2 ∨ η = 4) : ConstantTime isa (stK η).pre (stK η).pub (smallTable η) := by
  rcases hη with rfl | rfl
  · exact VG.Taint.constantTime (A := taint) (X86_64.Taint.ofRegs [.rdi, .rsi]) (st_agree 2) (by taint_decide)
  · exact VG.Taint.constantTime (A := taint) (X86_64.Taint.ofRegs [.rdi, .rsi]) (st_agree 4) (by taint_decide)

theorem smallTable_verified {η : Nat} (hη : η = 2 ∨ η = 4) : Verified X86_64.target (smallTable η) (smallTableContract η X86_64.abi) :=
  Verified.of_correct (smallTable_correct hη) (smallTable_ct hη) {
    pre := by sig_implies_pre [smallTableContract, smallTableSig, stK, X86_64.abi, X86_64.argRegs]
    post := by sig_implies_post [smallTableContract, smallTableSig, stK, X86_64.abi, X86_64.argRegs]
    pub := by sig_implies_pub [smallTableContract, smallTableSig, stK, X86_64.abi, X86_64.argRegs]
    sat := by
      refine ⟨wsat (32 * dd η) 1024, ?_⟩
      sig_pre [smallTableContract, smallTableSig, stK, X86_64.abi, X86_64.argRegs]
      rcases hη with rfl | rfl
      all_goals
        and_intros
        all_goals first
          | rfl
          | exact Region.disjoint_of_sep (by decide)
          | decide }

end VG.Proof.MlDsa.X86_64.Arith.SmallF

end

/-!
# ML-DSA signing on x86-64: the primitives it calls

The verified x86-64 implementations of the primitives (`prims`), and what the
proofs of signing need of them, with any implementation `v` of the polynomial
arithmetic (`prims_okWith`), with 32 bytes of stack for each call: their
contracts, and, of the samplers whose result signing branches on, that it
depends only on their public data and that they succeed only if the algorithm
finishes within `maxBounds` (from what their own proofs say they return,
`RejNttShort.correct` and `sampleInBall_correct`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Sign

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Sign
open VG.Proof.MlDsa.Sign
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlDsa.X86_64 (FnOk ArithImpl)

/-- The x86-64 implementations of the primitives. -/
def prims : Prims where
  ntt := Impl.MlDsa.X86_64.Arith.ntt
  invNtt := Impl.MlDsa.X86_64.Arith.nttInv
  mul := Impl.MlDsa.X86_64.Arith.mul
  add := Impl.MlDsa.X86_64.Arith.add
  sub := Impl.MlDsa.X86_64.Arith.sub
  ball := Impl.MlDsa.X86_64.Sample.sampleInBall .scalar
  highPack := Impl.MlDsa.X86_64.Round.W1.highPack false
  lowBits := Impl.MlDsa.X86_64.Round.lowBits
  normLt := Impl.MlDsa.X86_64.Round.normLt
  makeHint := Impl.MlDsa.X86_64.Round.makeHint
  bitPack := Impl.MlDsa.X86_64.Pack.bitPack
  bitUnpack := Impl.MlDsa.X86_64.Pack.bitUnpack
  hintBitPack := Impl.MlDsa.X86_64.Pack.hintBitPack
  rej8 := Impl.MlDsa.X86_64.Sample.Rej8.rej8 none
  expandMask4 := Impl.MlDsa.X86_64.Sample.Mask4.expandMask4
  expandMask8 := Impl.MlDsa.X86_64.Sample.Mask8.expandMask8 none
  addWin := Impl.MlDsa.X86_64.Arith.Small.addWindows false
  windows := Impl.MlDsa.X86_64.Arith.Small.windows
  smallTable := Impl.MlDsa.X86_64.Arith.Small.smallTable

/-- The primitives, with the polynomial arithmetic of `B`, and the sponge
functions and `SampleInBall` over the permutation `K`, called by their addresses if `vs`
(`Prims.viaSlots`). -/
def primsWith (B : Impl.MlDsa.X86_64.Arith.Backend) (vs : Bool := false)
    (K : Impl.Sha3.X86_64.Stream.Callee := .scalar) : Prims :=
  { prims with
    viaSlots := vs
    absorb := Impl.Sha3.X86_64.Stream.absorbWith K
    pad := Impl.Sha3.X86_64.Stream.padWith K
    squeeze := Impl.Sha3.X86_64.Stream.squeezeWith K
    ksfx := K.suffix
    ball := Impl.MlDsa.X86_64.Sample.sampleInBall K
    ntt := B.ntt
    invNtt := B.invNtt
    mul := B.mul
    add := B.add
    sub := B.sub
    rej8 := B.rej8
    expandMask4 := B.expandMask4
    expandMask8 := B.expandMask8
    ahead := B.ahead
    highPack := B.highPack
    lowBits := B.lowBits
    normLt := B.normLt
    makeHint := B.makeHint
    sfx := B.sfx
    asfx := B.asfx
    nsfx := B.nsfx
    montgomery := B.montgomery
    dot4 := B.dot4
    dot5 := B.dot5
    dot7 := B.dot7
    addWin := B.addWin
    bitPack := B.bitPack
    bitUnpack := B.bitUnpack }

/-- The primitives with every function of the polynomial arithmetic and every
sponge function empty, called by their addresses if `vs`. -/
def primsE (vs : Bool := false) : Prims :=
  { primsWith .empty vs with absorb := .block [], pad := .block [], squeeze := .block [], ball := .block [] }

theorem nosp_of {c : Prog isa} (h : c.allInstrs (fun i => !Taint.clobbers i .rsp) = true) : NoSp c := by
  rw [Code.allInstrs_eq] at h
  intro i hi
  simpa using List.all_eq_true.mp h i hi

/-- The stack signing gives each call. -/
abbrev signStack : Nat := 32

/-! ## The samplers' results -/

section
open VG.Proof.MlDsa.X86_64.Sample VG.Proof.MlDsa.Sample

theorem sb_pre (s : State) (h : (sampleInBallContract X86_64.abi 16).pre s) : sbK.pre s := by
  revert s h
  sig_implies_pre [Proof.MlDsa.sampleInBallContract, Proof.MlDsa.sampleInBallSig, sbK, X86_64.abi, X86_64.argRegs]

theorem sb_pub (s₁ s₂ : State) (h : (sampleInBallContract X86_64.abi 16).pub s₁ s₂) :
    tauOf s₁ = tauOf s₂ ∧
      bytesAt s₁.mem (s₁.gpr .rdi) (s₁.gpr .rsi).toNat = bytesAt s₂.mem (s₂.gpr .rdi) (s₂.gpr .rsi).toNat := by
  sig_pub [Proof.MlDsa.sampleInBallContract, Proof.MlDsa.sampleInBallSig, sbK, X86_64.abi, X86_64.argRegs] at h
  obtain ⟨_, hb, _, _, hdx, _, _⟩ := h
  exact ⟨by rw [tauOf, tauOf, hdx], VG.Proof.MlDsa.Sign.leakBytes_inj hb⟩

theorem sb_ret (Q : Proof.Sha3.X86_64.Permutation) {s s' : State} {tr : List Leak} (h : (sampleInBallContract X86_64.abi 16).pre s)
    (e : Exec isa (Impl.MlDsa.X86_64.Sample.sampleInBall Q.callee) s tr s') :
    (s'.gpr .rax).setWidth 32 =
      if (ballFold (tauOf s) (H (bytesAt s.mem (s.gpr .rdi) (s.gpr .rsi).toNat) 272)).2 = 256 then 1 else 0 := by
  obtain ⟨_, _, e', _, hq⟩ := sampleInBall_correct Q s (sb_pre s h)
  obtain ⟨-, rfl⟩ := Exec.det e e'
  exact hq.1

end

theorem one_ne_zero32 : (1 : BitVec 32) ≠ 0 := by decide

/-- A function of the polynomial arithmetic satisfies what the proofs of signing need of it. -/
def calleeOf {k : Nat → Contract isa} {c : Prog isa} (h : FnOk k c) : Callee k signStack c :=
  ⟨0, by decide, h.ver, h.nosp, h.mx, by have := h.depth; unfold signStack; omega_using [this]⟩

/-- The primitives, with the polynomial arithmetic of `v`, satisfy what the
proofs of signing need of them, with the variant's callees named `SL`. -/
def prims_okWithS (v : ArithImpl) (Q : Proof.Sha3.X86_64.Permutation) (vs : Bool) (SL : List String)
    (hsl : SlotsOk (primsWith v.code vs Q.callee) SL) :
    PrimsOk (primsWith v.code vs Q.callee) signStack SL where
  sl := hsl
  keccak := Proof.MlKem.X86_64.SpongeOk.of_permutation Q
  ntt := calleeOf v.ok.ntt
  invNtt := calleeOf v.ok.invNtt
  mul := calleeOf v.ok.mul
  add := calleeOf v.ok.add
  sub := calleeOf v.ok.sub
  ball := ⟨16, by decide, Proof.MlDsa.X86_64.Sample.sampleInBall_verified Q, Proof.MlDsa.X86_64.Sample.sampleInBall_nosp Q,
    Proof.MlDsa.X86_64.Sample.sampleInBall_noTouch Q, by
      show 8 * ((Impl.MlDsa.X86_64.Sample.sampleInBall Q.callee).depth + 1) ≤ signStack
      rw [Proof.MlDsa.X86_64.Sample.sampleInBall_depth Q]; decide⟩
  highPack := calleeOf v.ok.highPack
  lowBits := calleeOf v.ok.lowBits
  normLt := calleeOf v.ok.normLt
  makeHint := calleeOf v.ok.makeHint
  bitPack := calleeOf v.ok.bitPack
  bitUnpack := calleeOf v.ok.bitUnpack
  hintBitPack := (have h := Proof.MlKem.X86_64.nospMx_of (c := prims.hintBitPack) (by decide +kernel)
    ⟨0, by decide, Proof.MlDsa.X86_64.Pack.hintBitPack_verified, h.1, h.2, by decide +kernel⟩ : Callee _ signStack prims.hintBitPack)
  rej8 := ⟨24, by decide, v.ok.rej8.ver, v.ok.rej8.nosp, v.ok.rej8.mx, by
    have := v.ok.rej8.depth
    show 8 * (v.code.rej8.depth + 1) ≤ signStack
    unfold signStack; omega_using [this]⟩
  expandMask4 := ⟨24, by decide, v.ok.expandMask4.ver, v.ok.expandMask4.nosp, v.ok.expandMask4.mx, by
    have := v.ok.expandMask4.depth
    show 8 * (v.code.expandMask4.depth + 1) ≤ signStack
    unfold signStack; omega_using [this]⟩
  expandMask8 := ⟨24, by decide, v.ok.expandMask8.ver, v.ok.expandMask8.nosp, v.ok.expandMask8.mx, by
    have := v.ok.expandMask8.depth
    show 8 * (v.code.expandMask8.depth + 1) ≤ signStack
    unfold signStack; omega_using [this]⟩
  ahead := fun ℓ _ h => calleeOf (v.ok.ahead ℓ _ h)
  dot := fun c hc => calleeOf (v.ok.dot c hc)
  addWin := calleeOf v.ok.addWin
  windows := (have h := Proof.MlKem.X86_64.nospMx_of (c := prims.windows) (by decide +kernel)
    ⟨0, by decide, Proof.MlDsa.X86_64.Arith.SmallF.windows_verified, h.1, h.2, by decide +kernel⟩ : Callee _ signStack prims.windows)
  smallTable := fun η hη => (have h := Proof.MlKem.X86_64.nospMx_of (c := prims.smallTable η) (by rcases hη with rfl | rfl <;> decide +kernel)
    ⟨0, by decide, Proof.MlDsa.X86_64.Arith.SmallF.smallTable_verified hη, h.1, h.2, by rcases hη with rfl | rfl <;> decide +kernel⟩ :
      Callee _ signStack (prims.smallTable η))
  rej8Ret := v.ok.rej8.retPub
  rej8Max := fun s t s' h e h1 k hk => by
    rw [v.ok.rej8.ret _ _ _ h e] at h1
    exact Proof.MlDsa.X86_64.Rej8.rej8Res_max h1 hk (by decide)
  ballRet := by exact (fun s₁ s₂ t₁ t₂ s₁' s₂' ⟨h₁, h₂, hp⟩ e₁ e₂ =>
    ⟨(Proof.MlDsa.X86_64.Sample.sampleInBall_verified Q).2.1 s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂,
      show _ = _ by rw [sb_ret Q h₁ e₁, sb_ret Q h₂ e₂, (sb_pub s₁ s₂ hp).1, (sb_pub s₁ s₂ hp).2]⟩)
  ballMax := fun s t s' h e h1 => by
    rw [sb_ret Q h e] at h1
    by_cases hf : (VG.Proof.MlDsa.Sample.ballFold (VG.Proof.MlDsa.X86_64.Sample.tauOf s)
      (H (bytesAt s.mem (s.gpr .rdi) (s.gpr .rsi).toNat) 272)).2 = 256
    · rw [sampleInBall_mono (show 272 ≤ maxBounds.ball by decide) (VG.Proof.MlDsa.Sample.sampleInBall_some _ (by decide) hf)]; rfl
    · rw [ifn hf] at h1; exact absurd h1.symm one_ne_zero32
  hD := by decide
  hD' := by decide

/-- The primitives, with the polynomial arithmetic of `v`, called directly. -/
def prims_okWith (v : ArithImpl) : PrimsOk (primsWith v.code) signStack [] :=
  prims_okWithS v .scalar false [] fun _ _ _ h => Bool.noConfusion h

/-- The callees named for the parameter set's `ℓ` are those the slots hold. -/
theorem slotNames_ok (P : Prims) (ℓ : Nat) : SlotsOk P (slotNames P ℓ) := fun i hi hi' _ =>
  match i, hi, hi' with
  | 0, _, _ => rfl
  | 1, _, _ => rfl
  | 2, h, _ => absurd rfl h
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | 6, _, _ => rfl
  | 7, _, h => absurd rfl h
  | _ + 8, _, _ => rfl

/-- The primitives, with the polynomial arithmetic of `v`, called by their
addresses, which the slots hold for the parameter set's `ℓ`. -/
def prims_okWithV (v : ArithImpl) (Q : Proof.Sha3.X86_64.Permutation) (ℓ : Nat) :
    PrimsOk (primsWith v.code true Q.callee) signStack (slotNames (primsWith v.code true Q.callee) ℓ) :=
  prims_okWithS v Q true _ (slotNames_ok _ ℓ)

end VG.Proof.MlDsa.X86_64.Sign
