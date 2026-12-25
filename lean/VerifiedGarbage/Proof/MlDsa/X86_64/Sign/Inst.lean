module

public import VerifiedGarbage.Proof.Framework.X86_64.Taint
public import VerifiedGarbage.Proof.MlDsa.Arith.Representation
public import VerifiedGarbage.Proof.MlDsa.Sign.Bounds
public import VerifiedGarbage.Proof.MlDsa.Sign.Iter
public import VerifiedGarbage.Proof.MlDsa.SmallBits
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.AddWindows
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Backend
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.SmallTable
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
# ML-DSA on x86-64: `vg_mldsa_windows`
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

/-! ### The windows of the first coefficients -/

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

end VG.Proof.MlDsa.X86_64.Arith.SmallF

end

/-!
# ML-DSA signing on x86-64: the primitives it calls

The verified x86-64 implementations of the primitives (`prims`), and what the
proofs of signing need of them, with any implementation `v` of the polynomial
arithmetic (`prims_okWith`), with 48 bytes of stack for each call: their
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
  ball := Impl.MlDsa.X86_64.Sample.sampleInBall .scalar
  highPack := Impl.MlDsa.X86_64.Round.W1.highPack false
  lowBits := Impl.MlDsa.X86_64.Round.lowBits
  normLt := Impl.MlDsa.X86_64.Round.normLt
  hintT0 := Impl.MlDsa.X86_64.Arith.T0.hintT0 .sse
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
    rej8 := B.rej8
    expandMask4 := B.expandMask4
    expandMask8 := B.expandMask8
    ahead := B.ahead
    highPack := B.highPack
    lowBits := B.lowBits
    normLt := B.normLt
    hintT0 := B.hintT0
    sfx := B.sfx
    asfx := B.asfx
    nsfx := B.nsfx
    montgomery := B.montgomery
    dot4 := B.dot4
    dot5 := B.dot5
    dot7 := B.dot7
    addWin := B.addWin
    smallTable := B.smallTable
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
abbrev signStack : Nat := 48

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
  ball := ⟨16, by decide, Proof.MlDsa.X86_64.Sample.sampleInBall_verified Q, Proof.MlDsa.X86_64.Sample.sampleInBall_nosp Q,
    Proof.MlDsa.X86_64.Sample.sampleInBall_noTouch Q, by
      show 8 * ((Impl.MlDsa.X86_64.Sample.sampleInBall Q.callee).depth + 1) ≤ signStack
      rw [Proof.MlDsa.X86_64.Sample.sampleInBall_depth Q]; decide⟩
  highPack := calleeOf v.ok.highPack
  lowBits := calleeOf v.ok.lowBits
  normLt := calleeOf v.ok.normLt
  hintT0 := calleeOf v.ok.hintT0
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
  smallTable := fun η hη => calleeOf (v.ok.smallTable η hη)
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
  prims_okWithS v .scalar false [] fun _ _ _ _ h => Bool.noConfusion h

/-- The callees named for the parameter set's `ℓ` are those the slots hold. -/
theorem slotNames_ok (P : Prims) (ℓ : Nat) : SlotsOk P (slotNames P ℓ) := fun i hi hi' hi'' _ =>
  match i, hi, hi', hi'' with
  | 0, _, _, _ => rfl
  | 1, _, _, _ => rfl
  | 2, h, _, _ => absurd rfl h
  | 3, _, _, _ => rfl
  | 4, _, h, _ => absurd rfl h
  | 5, _, _, _ => rfl
  | 6, _, _, _ => rfl
  | 7, _, _, _ => rfl
  | 8, _, _, _ => rfl
  | 9, _, _, _ => rfl
  | 10, _, _, _ => rfl
  | 11, _, _, _ => rfl
  | 12, _, _, _ => rfl
  | 13, _, _, _ => rfl
  | 14, _, _, _ => rfl
  | 15, _, _, _ => rfl
  | 16, _, _, h => absurd rfl h
  | _ + 17, _, _, _ => rfl

/-- The primitives, with the polynomial arithmetic of `v`, called by their
addresses, which the slots hold for the parameter set's `ℓ`. -/
def prims_okWithV (v : ArithImpl) (Q : Proof.Sha3.X86_64.Permutation) (ℓ : Nat) :
    PrimsOk (primsWith v.code true Q.callee) signStack (slotNames (primsWith v.code true Q.callee) ℓ) :=
  prims_okWithS v Q true _ (slotNames_ok _ ℓ)

end VG.Proof.MlDsa.X86_64.Sign
