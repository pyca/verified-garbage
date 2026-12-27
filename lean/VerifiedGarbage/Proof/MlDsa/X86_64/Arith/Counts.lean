module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.WindowsZ
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.WindowsZ
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Half
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Windows
public import VerifiedGarbage.Proof.MlDsa.SmallBits
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.X86_64.Syms
import VerifiedGarbage.Proof.Framework.X86_64.Words
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Inline
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.T0
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.VLay
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.VLay21
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Lazy
import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
import VerifiedGarbage.Proof.Framework.X86_64.Taint
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.WindowsZ
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.AddWindows
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Avx512
meta import VerifiedGarbage.Proof.Framework.X86_64.Taint

/-!
# ML-DSA on x86-64: the counts of `vg_mldsa_windows_avx512`

The challenge's coefficients become bytes, -1 for 1 and 1 for -1, whose sums up
to each coefficient, with the number of 1s, are how many windows have `-s`
there.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Arith.WindowsZ

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Arith VG.Impl.MlDsa.X86_64.Arith.WindowsZ
open VG.Proof.MlDsa.X86_64.Arith (ea_atD)
open VG.Proof.MlDsa.X86_64.Arith.ZDot (ZOnly setZ_ok lane_readW512)
open VG.Proof.MlDsa.X86_64.Arith.Avx512 (DUpd wp_zop upd_subd upd_mulld perm_get upd_perm zstore_ok)
open VG.Proof.MlDsa.X86_64.Arith.AddWindows (relCount taintEx)
open VG.Proof.MlDsa.X86_64.Half
open VG.Proof.MlKem.X86_64 (Keep XOnly ifp ifn GOnly add_ofNat_zero wp_countdown writesIn writesOnly_of
  gprPreserved_of WP.keep Rel2 relInv relStart taintRel retR)
open VG.Spec.MlDsa (q)
open VG.Proof.MlDsa.Arith
open VG.Proof.MlDsa (coeffAt winOffs ChalAt flips)
open VG.Proof.MlDsa.SmallBits (sumB sumB_congr sumB_add sg ng flips_byte flips_le pf pf_all)

/-! ## The sums of bytes -/

/-- A coefficient of the challenge as a byte: -1 for 1, and 1 for `q - 1`. -/
def sx (c : Nat) : BitVec 8 := -sg c

theorem sumB_neg (f : Nat → BitVec 8) : ∀ n, sumB (fun i => -f i) n = -sumB f n
  | 0 => by rw [sumB, sumB]; decide
  | n + 1 => by rw [sumB, sumB, sumB_neg f n, BitVec.neg_add, BitVec.sub_eq_add_neg]

/-- The number of windows. -/
theorem len_byte (c : Nat → Nat) : ∀ n, BitVec.ofNat 8 (winOffs c n).length = sumB (fun i => sg (c i)) n - sumB (fun i => ng (c i)) n - sumB (fun i => ng (c i)) n
  | 0 => by rw [winOffs, sumB, sumB]; decide
  | n + 1 => by
    have key : BitVec.ofNat 8 (if c n = 0 then ([] : List Nat) else [256 - n + if c n = 1 then 0 else 256]).length = sg (c n) - ng (c n) - ng (c n) := by
      rcases (by omega_using [] : c n = 0 ∨ c n = 1 ∨ (c n ≠ 0 ∧ c n ≠ 1)) with e | e | ⟨e, e'⟩
      · rw [ifp e, sg, ng, ifp e, ifp e]; rfl
      · rw [ifn (by rw [e]; decide), sg, ng, e]; show 1#8 = _; decide
      · rw [ifn e, sg, ng, ifn e, ifn e, ifn e', ifn e', ifn e']; show 1#8 = _; decide
    rw [winOffs, List.length_append, BitVec.ofNat_add, len_byte c n, key, sumB, sumB]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    ac_rfl

/-- The number of 1s. -/
abbrev ones (c : Nat → Nat) : Nat := flips c 255 256

/-- The number of windows with `-s` at coefficient `j`. -/
abbrev negs (c : Nat → Nat) (j : Nat) : Nat := (winOffs c 256).length - flips c j 256

theorem negs_byte (c : Nat → Nat) {j : Nat} (hj : j < 256) :
    BitVec.ofNat 8 (negs c j) = sumB (fun i => sx (c i)) (j + 1) + BitVec.ofNat 8 (ones c) := by
  have h1 := flips_byte c j 256
  have h2 := flips_byte c 255 256
  have h3 := len_byte c 256
  have h4 : BitVec.ofNat 8 (negs c j) = BitVec.ofNat 8 (winOffs c 256).length - BitVec.ofNat 8 (flips c j 256) := by
    have h := flips_le c j 256
    refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    show ((winOffs c 256).length - flips c j 256) % _ = _
    omega_using [h]
  rw [Nat.min_eq_right (by omega_using [hj])] at h1
  rw [Nat.min_self] at h2
  rw [h4, h3, h1, ones, h2, show (fun i => sx (c i)) = fun i => -(sg (c i)) from rfl, sumB_neg]
  generalize sumB (fun i => sg (c i)) 256 = a
  generalize sumB (fun i => ng (c i)) 256 = b
  generalize sumB (fun i => sg (c i)) (j + 1) = d
  calc a - b - b - (d - b) = -d + (a + -b) + (-b + b) := by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    _ = -d + (a - b) := by rw [BitVec.add_left_neg, BitVec.add_zero, ← BitVec.sub_eq_add_neg]

/-- The sum of all, and how many ones there are. -/
theorem ones_byte (c : Nat → Nat) {t : Nat} (ht : t = (winOffs c 256).length) (h60 : t ≤ 60) {x : BitVec 64}
    (hx : x.extractLsb' 0 8 = sumB (fun i => sx (c i)) 256) :
    (((BitVec.ofNat 64 t - x) &&& 255#64) >>> 1).toNat = ones c := by
  have h2 := flips_byte c 255 256
  have h3 := len_byte c 256
  have h5 := flips_le c 255 256
  rw [← ht] at h3 h5
  rw [Nat.min_self] at h2
  rw [show (fun i => sx (c i)) = fun i => -(sg (c i)) from rfl, sumB_neg] at hx
  have e : (BitVec.ofNat 64 t - x).extractLsb' 0 8 = BitVec.ofNat 8 (2 * ones c) := by
    have e1 : (BitVec.ofNat 64 t - x).extractLsb' 0 8 = BitVec.ofNat 8 t - x.extractLsb' 0 8 := by
      refine BitVec.eq_of_toNat_eq ?_
      simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega_using []
    rw [e1, hx, h3, Nat.two_mul, BitVec.ofNat_add, h2]
    generalize sumB (fun i => sg (c i)) 256 = a
    generalize sumB (fun i => ng (c i)) 256 = b
    bv_omega
  have e2 := congrArg BitVec.toNat e
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofNat] at e2
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_and, show (255#64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, e2, Nat.shiftRight_eq_div_pow]
  show 2 * flips c 255 256 % 2 ^ 8 / 2 ^ 1 = flips c 255 256
  omega_using [h5, h60]

/-! ## Sixteen coefficients -/

theorem byte_packsswb (a b : BitVec 128) {i : Nat} (hi : i < 16) :
    byte (XBinOp.eval .packsswb a b) i = satSignedByte (if i < 8 then word a i else word b (i - 8)) := by
  simp only [XBinOp.eval]
  rw [byte_ofBytes _ hi]
  split <;> rfl

theorem byte_pslldq (x : BitVec 128) {n e : Nat} (hn : 0 < n ∧ n < 16) (he : e < 16) :
    byte (XShiftOp.eval .pslldq x (BitVec.ofNat 8 n)) e = if e < n then 0 else byte x (e - n) := by
  have en : min (BitVec.ofNat 8 n).toNat 16 = n := by rw [BitVec.toNat_ofNat]; omega_using [hn]
  rw [show XShiftOp.eval .pslldq x (BitVec.ofNat 8 n) = x <<< (min (BitVec.ofNat 8 n).toNat 16 * 8) from rfl, en]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [byte, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_shiftLeft,
    decide_eq_true (show 8 * e + i < 128 by omega_using [he, hi])]
  by_cases c : e < n
  · rw [ite_eq_left c, decide_eq_true (show 8 * e + i < n * 8 by omega_using [c, hi]), Bool.not_true, Bool.false_and]
    exact BitVec.getLsbD_zero.symm
  · rw [ite_eq_right c, decide_eq_false (show ¬8 * e + i < n * 8 by omega_using [c]), Bool.not_false, Bool.true_and,
      BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and]
    exact congrArg _ (by omega_using [c])

/-- One step of the sums. -/
theorem byte_pre {x : BitVec 128} {f : Nat → BitVec 8} {n : Nat} (hn : 0 < n ∧ n < 16) (h : ∀ e < 16, byte x e = f e) : ∀ e < 16,
    byte (XBinOp.eval .paddb x (XShiftOp.eval .pslldq x (BitVec.ofNat 8 n))) e = pf n f e := fun e he => by
  rw [show XBinOp.eval .paddb x (XShiftOp.eval .pslldq x (BitVec.ofNat 8 n)) =
    ofBytes (fun i => byte x i + byte (XShiftOp.eval .pslldq x (BitVec.ofNat 8 n)) i) from rfl, byte_ofBytes _ he, byte_pslldq _ hn he, h e he, pf]
  refine congrArg (f e + ·) ?_
  split
  · rfl
  · exact h _ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) he)

/-- The selectors of `cntBody`. -/
def selA : BitVec 128 := 0x0100000000000000#64 ++ 0x000000000000ff00#64
@[inherit_doc selA] def selB : BitVec 128 := 0x0f0f0f0f0f0f0f0f#64 ++ 0x0f0f0f0f0f0f0f0f#64

/-- The byte of a coefficient. -/
theorem byte_co {x : BitVec 32} (hx : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = q - 1) :
    sel selA (satSignedByte (satSignedWord x)) = sx x.toNat := by
  have e : x = 0 ∨ x = 1 ∨ x = 8380416 := by
    rcases hx with h | h | h
    · exact .inl (BitVec.eq_of_toNat_eq h)
    · exact .inr (.inl (BitVec.eq_of_toNat_eq h))
    · exact .inr (.inr (BitVec.eq_of_toNat_eq h))
  rcases e with rfl | rfl | rfl <;> decide

theorem byte_shuf (a b : BitVec 128) {i : Nat} (hi : i < 16) : byte (XBinOp.eval .pshufb a b) i = sel a (byte b i) := by
  rw [show XBinOp.eval .pshufb a b = ofBytes (fun i => sel a (byte b i)) from rfl, byte_ofBytes _ hi]

/-- The bytes of sixteen coefficients. -/
theorem bytes16 {X : Nat → BitVec 128} {c : Nat → BitVec 32} (hc : ∀ e < 16, (c e).toNat = 0 ∨ (c e).toNat = 1 ∨ (c e).toNat = q - 1)
    (hX : ∀ k < 4, ∀ e < 4, dword (X k) e = c (4 * k + e)) {e : Nat} (he : e < 16) :
    byte (XBinOp.eval .pshufb selA (XBinOp.eval .packsswb (XBinOp.eval .packssdw (X 0) (X 1)) (XBinOp.eval .packssdw (X 2) (X 3)))) e = sx (c e).toNat := by
  rw [byte_shuf _ _ he, byte_packsswb _ _ he, ← byte_co (hc e he)]
  refine congrArg (fun w => sel selA (satSignedByte w)) ?_
  by_cases h8 : e < 8
  · rw [ifp h8, word_packssdw _ _ h8]
    by_cases h4 : e < 4
    · rw [ifp h4, hX 0 (by decide) e h4]; exact congrArg (fun i => satSignedWord (c i)) (by omega_using [])
    · rw [ifn h4, hX 1 (by decide) _ (by omega_using [h8, h4])]; exact congrArg (fun i => satSignedWord (c i)) (by omega_using [h4])
  · rw [ifn h8, word_packssdw _ _ (by omega_using [he, h8])]
    by_cases h4 : e - 8 < 4
    · rw [ifp h4, hX 2 (by decide) _ h4]; exact congrArg (fun i => satSignedWord (c i)) (by omega_using [h8])
    · rw [ifn h4, hX 3 (by decide) _ (by omega_using [he, h4])]; exact congrArg (fun i => satSignedWord (c i)) (by omega_using [h4])

/-! ## Instructions on 128 bits -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

theorem xmm_zlane (s : State) (r : XReg) : s.zlane r 0 = s.xmm r := rfl

theorem set128_ok (s : State) (d : XReg) (lo hi : BitVec 128) : (s.setV .l128 d lo hi).xmm d = lo ∧ ZOnly [d] s (s.setV .l128 d lo hi) :=
  ⟨by rw [← xmm_zlane, State.zlane_setV128 _ _ _ _ _ (by decide), ifp rfl, ifp rfl],
    { toVKeep := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, lane := fun r hr l hl => by
        rw [State.zlane_setV128 _ _ _ _ _ hl, ifn (by simpa using hr)] }⟩

theorem zx {rs : List XReg} {s s' : State} (o : ZOnly rs s s') {r : XReg} (hr : r ∉ rs) : s'.xmm r = s.xmm r := o.lane r hr 0 (by decide)

theorem vb_ok (op : VBinOp) (d a b : XReg) (k : ∀ s', s'.xmm d = op.sse.eval (s.xmm a) (s.xmm b) ∧ ZOnly [d] s s' → WP isa (.block is) s' Q) :
    WP isa (.block (vb op d a b :: is)) s Q :=
  WP.block_cons_iff.mpr ⟨_, by simp only [vb, exec, VOp.exec]; rfl, k _ (set128_ok s d _ _)⟩

theorem vshl_ok (d a : XReg) (n : BitVec 8) (k : ∀ s', s'.xmm d = XShiftOp.eval .pslldq (s.xmm a) n ∧ ZOnly [d] s s' → WP isa (.block is) s' Q) :
    WP isa (.block (.vop (.vshift .pslldq .l128 d a n) :: is)) s Q :=
  WP.block_cons_iff.mpr ⟨_, by simp only [exec, VOp.exec]; rfl, k _ (set128_ok s d _ _)⟩

theorem vld_ok {d : XReg} {m : MemOp} (hr : InRegions (s.rd ++ s.wr) (s.ea m) 16)
    (k : ∀ s', s'.xmm d = s.mem.readW (s.ea m) 128 ∧ ZOnly [d] s s' → WP isa (.block is) s' Q) :
    WP isa (.block (.vmovdquLoad .l128 d m :: is)) s Q :=
  WP.block_cons_iff.mpr ⟨_, by simp only [exec, State.load128, hr, ite_true, Option.map_some]; rfl, k _ (set128_ok s d _ _)⟩

/-- The sums' next step. -/
theorem pre_ok {n : Nat} (hn : 0 < n ∧ n < 16) {f : Nat → BitVec 8} (h : ∀ e < 16, byte (s.xmm .xmm0) e = f e)
    (k : ∀ s', (∀ e < 16, byte (s'.xmm .xmm0) e = pf n f e) ∧ ZOnly [.xmm1, .xmm0] s s' → WP isa (.block is) s' Q) : WP isa (.block (pre n ++ is)) s Q :=
  vshl_ok _ _ _ fun s1 ⟨v1, o1⟩ => vb_ok _ _ _ _ fun s2 ⟨v2, o2⟩ => k s2 ⟨fun e he => by
    rw [v2, v1, zx o1 (by decide)]; exact byte_pre hn h e he, o1.trans o2⟩

end

/-! ## The sums -/

section
variable (σ : State)

/-- The sum of the bytes of the first `n` coefficients. -/
abbrev Sx (n : Nat) : BitVec 8 := sumB (fun i => sx (chalOf σ.mem (σ.gpr .rdi) i)) n

/-- `vg_mldsa_windows_avx512(c = rdi, w = rsi, b = rdx, tau = rcx, k = r8, bias = r9)`. -/
def wnK : Contract isa where
  pre s := s.rd = [pR (s.gpr .rdi)] ∧ s.wr = [⟨s.gpr .rsi, 244⟩, ⟨s.gpr .rdx, 2048⟩] ∧ (pR (s.gpr .rdi)).Disjoint ⟨s.gpr .rsi, 244⟩ ∧
    (pR (s.gpr .rdi)).Disjoint ⟨s.gpr .rdx, 2048⟩ ∧ (Region.mk (s.gpr .rsi) 244).Disjoint ⟨s.gpr .rdx, 2048⟩ ∧
    (retR s).Disjoint ⟨s.gpr .rsi, 244⟩ ∧ (retR s).Disjoint ⟨s.gpr .rdx, 2048⟩ ∧
    CntPre s.mem (s.gpr .rdi) (s.gpr .rcx).toNat (s.gpr .r8).toNat (s.gpr .r9).toNat
  post s s' := (∀ i < (winOffs (chalOf s.mem (s.gpr .rdi)) 256).length,
      (coeffAt s'.mem (s.gpr .rsi) i).toNat = (winOffs (chalOf s.mem (s.gpr .rdi)) 256).getD i 0) ∧
    ∀ j < 256, (coeffAt s'.mem (s.gpr .rdx) j).toInt = ((s.gpr .r8).toNat * negs (chalOf s.mem (s.gpr .rdi)) j : Nat) - ((s.gpr .r9).toNat : Int) ∧
      (coeffAt s'.mem (s.gpr .rdx) (256 + j)).toInt = ((s.gpr .r8).toNat * flips (chalOf s.mem (s.gpr .rdi)) j 256 : Nat) - ((s.gpr .r9).toNat : Int)
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧ s₁.gpr .rcx = s₂.gpr .rcx ∧
    s₁.gpr .r8 = s₂.gpr .r8 ∧ s₁.gpr .r9 = s₂.gpr .r9 ∧ s₁.gpr .rsp = s₂.gpr .rsp ∧
    Spec.MlDsa.leakBytes (Spec.Sha3.bytesAt s₁.mem (s₁.gpr .rdi) 1024) = Spec.MlDsa.leakBytes (Spec.Sha3.bytesAt s₂.mem (s₂.gpr .rdi) 1024)

/-- After `16 i` coefficients. -/
structure Cb (i : Nat) (s : State) : Prop where
  keep : Keep [.rax, .rdi, .r10, .r11] σ s
  rdi : s.gpr .rdi = coeffAddr (σ.gpr .rdi) (16 * i)
  r11 : s.gpr .r11 = σ.gpr .rdx + BitVec.ofNat 64 (1792 + 16 * i)
  x4 : s.xmm .xmm4 = selA
  x5 : s.xmm .xmm5 = selB
  x6 : ∀ e < 16, byte (s.xmm .xmm6) e = Sx σ (16 * i)
  mem : ∀ j < 16 * i, s.mem (σ.gpr .rdx + BitVec.ofNat 64 (1792 + j)) = Sx σ (j + 1)
  fr : Frame [⟨σ.gpr .rdx, 2048⟩] σ.mem s.mem

end

variable {σ : State}

theorem co_at (hp : wnK.pre σ) {i : Nat} {s : State} (h : Cb σ i s) {j : Nat} (hj : j < 256) :
    s.mem.readW (coeffAddr (σ.gpr .rdi) j) 32 = coeffAt σ.mem (σ.gpr .rdi) j :=
  h.fr.readW (coeff_contains _ (by rw [n_eq]; exact hj)) (fun r hr => by rw [List.mem_singleton.mp hr]; exact hp.2.2.2.1) (by decide)

theorem co_reg (hp : wnK.pre σ) {s : State} (hr : s.rd = σ.rd) {i k : Nat} (hi : i + k ≤ 256) :
    InRegions (s.rd ++ s.wr) (coeffAddr (σ.gpr .rdi) i) (4 * k) :=
  ⟨pR (σ.gpr .rdi), by rw [hr, hp.1]; simp, Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])⟩

/-- The registers that `cntBody` writes. -/
abbrev bdR : List XReg := [.xmm0, .xmm1, .xmm2, .xmm3, .xmm6]

theorem selB_all (x : BitVec 128) {e : Nat} (he : e < 16) : byte (XBinOp.eval .pshufb x selB) e = byte x 15 := by
  rw [byte_shuf _ _ he, (by decide : ∀ e < 16, byte selB e = 15#8) e he]
  exact sel_lt x 15 (by decide)

/-- The end of `cntBody`: the store, and the pointers. -/
theorem put_ok {s : State} (hr : InRegions s.wr (s.gpr .r11) 16) : WP isa (.block ([.vmovdquStore .l128 (at_ .r11 0) .xmm0,
    .alu .add .rdi (.imm 64), .alu .add .r11 (.imm 16), .alu .sub .r10 (.imm 1)] : List Instr)) s fun s' =>
      Keep [.rdi, .r10, .r11] s s' ∧ s'.xmm = s.xmm ∧ s'.mem = s.mem.writeW (s.gpr .r11) (s.xmm .xmm0) ∧
      s'.gpr .rdi = s.gpr .rdi + BitVec.ofNat 64 64 ∧ s'.gpr .r11 = s.gpr .r11 + BitVec.ofNat 64 16 ∧
      s'.gpr .r10 = s.gpr .r10 - 1 ∧ s'.zf = some (s.gpr .r10 - 1 == 0) := by
  vrund [hr, State.store128, show BitVec.signExtend 64 (64 : BitVec 32) = BitVec.ofNat 64 64 from rfl, show BitVec.signExtend 64 (16 : BitVec 32) = BitVec.ofNat 64 16 from rfl]
  exact ⟨fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hr, ite_false], rfl, rfl⟩

theorem w128 (m : Mem) (a : Addr) (v : BitVec 128) {k : Nat} (h : k < 16) : (m.writeW a v) (a + BitVec.ofNat 64 k) = byte v k := by
  have e : (a + BitVec.ofNat 64 k - a).toNat = k := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega_using [h]
  simp only [Mem.writeW, Mem.write, e, show k < 128 / 8 from h, ite_true]
  exact congrArg (BitVec.extractLsb' _ _) (BitVec.setWidth_eq v)

theorem w128_off (m : Mem) (p : Addr) (v : BitVec 128) {a b : Nat} (h : b < a) (ha : a ≤ 2048) :
    (m.writeW (p + BitVec.ofNat 64 a) v) (p + BitVec.ofNat 64 b) = m (p + BitVec.ofNat 64 b) := by
  have e : 16 ≤ (p + BitVec.ofNat 64 b - (p + BitVec.ofNat 64 a)).toNat := by
    rw [show p + BitVec.ofNat 64 b - (p + BitVec.ofNat 64 a) = BitVec.ofNat 64 b - BitVec.ofNat 64 a by
      rw [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.add_assoc _ (-p), BitVec.add_comm _ (-p),
        BitVec.add_assoc (-p), ← BitVec.add_assoc p, BitVec.add_right_neg, BitVec.zero_add], BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega_using [h, ha]
  simp only [Mem.writeW, Mem.write, show ¬(p + BitVec.ofNat 64 b - (p + BitVec.ofNat 64 a)).toNat < 128 / 8 by omega_using [e], ite_false]

/-- The sums of sixteen coefficients, from those before. -/
theorem sum16 (f : Nat → BitVec 8) (n : Nat) {e : Nat} : sumB (fun k => f (n + k)) (e + 1) + sumB f n = sumB f (n + e + 1) := by
  rw [show n + e + 1 = n + (e + 1) from rfl, sumB_add f n (e + 1), BitVec.add_comm]

theorem cntBody_ok (hp : wnK.pre σ) {i : Nat} (hi : i < 16) {s : State} (h : Cb σ i s) :
    WP isa (.block cntBody) s fun s' => Cb σ (i + 1) s' ∧ s'.gpr .r10 = s.gpr .r10 - 1 ∧ s'.zf = some (s.gpr .r10 - 1 == 0) := by
  have ha (k : Nat) : s.ea (at_ .rdi (16 * k)) = coeffAddr (σ.gpr .rdi) (16 * i + 4 * k) := by
    rw [ea_atD, h.rdi, show 16 * k = 4 * (4 * k) by omega_using []]; exact coeffAddr_add _ _ _
  have hr (k : Nat) (hk : k < 4) : InRegions (s.rd ++ s.wr) (s.ea (at_ .rdi (16 * k))) 16 := by
    rw [ha]; exact co_reg hp h.keep.2.1 (k := 4) (by omega_using [hi, hk])
  have hd (k : Nat) (hk : k < 4) (e : Nat) (he : e < 4) : dword (s.mem.readW (s.ea (at_ .rdi (16 * k))) 128) e =
      coeffAt σ.mem (σ.gpr .rdi) (16 * i + (4 * k + e)) := by
    rw [ha, dword_readW _ _ he, coeffAddr_add, co_at hp h (by omega_using [hi, hk, he]), Nat.add_assoc]
  have hb := @bytes16 (fun k => s.mem.readW (s.ea (at_ .rdi (16 * k))) 128) (fun e => coeffAt σ.mem (σ.gpr .rdi) (16 * i + e))
    (fun e he => hp.2.2.2.2.2.2.2.chal.co _ (by omega_using [hi, he])) hd
  have hw : InRegions s.wr (s.gpr .r11) 16 := by
    refine ⟨⟨σ.gpr .rdx, 2048⟩, by rw [h.keep.2.2, hp.2.1]; simp, ?_⟩
    rw [h.r11]; exact Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])
  refine vld_ok (hr 0 (by decide)) fun s1 ⟨v1, o1⟩ => ?_
  have e1 (k : Nat) : s1.ea (at_ .rdi (16 * k)) = s.ea (at_ .rdi (16 * k)) := by rw [ea_atD, ea_atD, o1.gpr]
  refine vld_ok (m := at_ .rdi (16 * 1)) (by rw [e1, o1.rd, o1.wr]; exact hr 1 (by decide)) fun s2 ⟨v2, o2⟩ => ?_
  have e2 (k : Nat) : s2.ea (at_ .rdi (16 * k)) = s.ea (at_ .rdi (16 * k)) := by rw [← e1, ea_atD, ea_atD, o2.gpr]
  refine vld_ok (m := at_ .rdi (16 * 2)) (by rw [e2, o2.rd, o2.wr, o1.rd, o1.wr]; exact hr 2 (by decide)) fun s3 ⟨v3, o3⟩ => ?_
  have e3 (k : Nat) : s3.ea (at_ .rdi (16 * k)) = s.ea (at_ .rdi (16 * k)) := by rw [← e2, ea_atD, ea_atD, o3.gpr]
  refine vld_ok (m := at_ .rdi (16 * 3)) (by rw [e3, o3.rd, o3.wr, o2.rd, o2.wr, o1.rd, o1.wr]; exact hr 3 (by decide)) fun s4 ⟨v4, o4⟩ => ?_
  rw [e1, o1.mem] at v2
  rw [e2, o2.mem, o1.mem] at v3
  rw [e3, o3.mem, o2.mem, o1.mem] at v4
  refine vb_ok _ _ _ _ fun s5 ⟨v5, o5⟩ => vb_ok _ _ _ _ fun s6 ⟨v6, o6⟩ => vb_ok _ _ _ _ fun s7 ⟨v7, o7⟩ => vb_ok _ _ _ _ fun s8 ⟨v8, o8⟩ => ?_
  have x4 : s7.xmm .xmm4 = selA := by
    rw [zx o7 (by decide), zx o6 (by decide), zx o5 (by decide), zx o4 (by decide), zx o3 (by decide), zx o2 (by decide), zx o1 (by decide), h.x4]
  have b8 : ∀ e < 16, byte (s8.xmm .xmm0) e = sx (chalOf σ.mem (σ.gpr .rdi) (16 * i + e)) := fun e he => by
    rw [v8, x4, v7, zx o6 (by decide), v5, v6, zx o5 (by decide), zx o5 (by decide), v4, zx o4 (by decide), zx o4 (by decide), zx o4 (by decide),
      v3, zx o3 (by decide), zx o3 (by decide), v2, zx o2 (by decide), v1]
    exact hb he
  refine pre_ok (by decide) b8 fun s9 ⟨b9, o9⟩ => pre_ok (by decide) b9 fun s10 ⟨b10, o10⟩ => pre_ok (by decide) b10 fun s11 ⟨b11, o11⟩ =>
    pre_ok (by decide) b11 fun s12 ⟨b12, o12⟩ => vb_ok _ _ _ _ fun s13 ⟨v13, o13⟩ => vb_ok _ _ _ _ fun s14 ⟨v14, o14⟩ => ?_
  have o := (((((((((((((o1.trans o2).trans o3).trans o4).trans o5).trans o6).trans o7).trans o8).trans o9).trans o10).trans o11).trans o12).trans o13).trans o14).mono
    (rs' := bdR) (by decide)
  have b13 : ∀ e < 16, byte (s14.xmm .xmm0) e = Sx σ (16 * i + e + 1) := fun e he => by
    rw [zx o14 (by decide), v13, show VBinOp.vpaddb.sse = .paddb from rfl,
      show XBinOp.eval .paddb (s12.xmm .xmm0) (s12.xmm .xmm6) = ofBytes (fun i => byte (s12.xmm .xmm0) i + byte (s12.xmm .xmm6) i) from rfl, byte_ofBytes _ he,
      b12 e he, pf_all _ e he, zx o12 (by decide), zx o11 (by decide), zx o10 (by decide), zx o9 (by decide), zx o8 (by decide), zx o7 (by decide),
      zx o6 (by decide), zx o5 (by decide), zx o4 (by decide), zx o3 (by decide), zx o2 (by decide), zx o1 (by decide), h.x6 e he]
    exact sum16 (fun k => sx (chalOf σ.mem (σ.gpr .rdi) k)) (16 * i)
  have x5 : s13.xmm .xmm5 = selB := by
    rw [zx o13 (by decide), zx o12 (by decide), zx o11 (by decide), zx o10 (by decide), zx o9 (by decide), zx o8 (by decide), zx o7 (by decide),
      zx o6 (by decide), zx o5 (by decide), zx o4 (by decide), zx o3 (by decide), zx o2 (by decide), zx o1 (by decide), h.x5]
  have b14 : ∀ e < 16, byte (s14.xmm .xmm6) e = Sx σ (16 * (i + 1)) := fun e he => by
    rw [v14, x5]
    refine (selB_all _ he).trans ?_
    rw [← zx o14 (by decide), b13 15 (by decide)]
    exact congrArg (Sx σ) (by omega_using [])
  refine WP.mono (put_ok (by rw [o.wr, o.gpr]; exact hw)) fun s' ⟨k, hx, hm, hdi, h11, h10, hz⟩ => ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, fun j hj => ?_, ?_⟩, ?_, ?_⟩
  · refine (h.keep.trans (⟨fun r _ => congrFun o.gpr r, o.rd, o.wr⟩ : Keep [] s s14) |>.trans k).mono (by decide)
  · rw [hdi, o.gpr, h.rdi]; exact coeffAddr_add _ _ 16
  · rw [h11, o.gpr, h.r11, Offset.add_add]; exact congrArg (fun x => _ + BitVec.ofNat 64 x) (by omega_using [])
  · rw [hx, zx o (by decide), h.x4]
  · rw [hx, zx o (by decide), h.x5]
  · rw [hx]; exact b14
  · rw [hm, o.gpr, o.mem, h.r11]
    by_cases c : j < 16 * i
    · rw [w128_off _ _ _ (by omega_using [c]) (by omega_using [hi])]; exact h.mem j c
    · have e : σ.gpr .rdx + BitVec.ofNat 64 (1792 + j) = σ.gpr .rdx + BitVec.ofNat 64 (1792 + 16 * i) + BitVec.ofNat 64 (j - 16 * i) := by
        rw [Offset.add_add]; exact congrArg (fun x => _ + BitVec.ofNat 64 x) (by omega_using [c])
      rw [e, w128 _ _ _ (by omega_using [hj, c]), b13 _ (by omega_using [hj, c])]
      exact congrArg (Sx σ) (by omega_using [c])
  · rw [hm, o.gpr, o.mem, h.r11]
    exact h.fr.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi]))
  · rw [h10, o.gpr]
  · rw [hz, o.gpr]

/-! ## The start -/

theorem vtbl_ok {is : List Instr} {s : State} {Q : State → Prop} {d : XReg} {o : Nat} (ho : o = 0 ∨ o = 32) (hb : s.gpr .rax = s.syms cntTbl)
    (k : ∀ s', s'.xmm d = (if o = 0 then selA else selB) ∧ ZOnly [d] s s' ∧ s'.syms = s.syms → WP isa (.block is) s' Q) :
    WP isa (.block (.vmovdquTbl d (at_ .rax o) cntTbl cntTab :: is)) s Q := by
  have hn : (s.ea (at_ .rax o) - s.gpr (at_ .rax o).base).toNat = o := by
    rw [ea_atD, show (at_ .rax o).base = .rax from rfl, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    rcases ho with rfl | rfl <;> decide
  refine WP.block_cons_iff.mpr ⟨s.setV .l256 d (cntTab.getD (o / 8 + 1) 0 ++ cntTab.getD (o / 8 + 0) 0) (cntTab.getD (o / 8 + 3) 0 ++ cntTab.getD (o / 8 + 2) 0), by
    simp only [exec, hn]
    exact ifp ⟨hb, by rcases ho with rfl | rfl <;> decide, by rcases ho with rfl | rfl <;> decide⟩ _ _, k _ ⟨?_, ?_, rfl⟩⟩
  · rw [RegUpd.xmm_setV, ifp rfl]
    rcases ho with rfl | rfl <;> decide
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun r hr l hl => ?_⟩
    rw [List.mem_singleton] at hr
    simp only [State.zlane, State.lane, State.setV, hr, ite_false]

theorem ptr0_ok (s : State) : WP isa (.block [.mov .r11 (.reg .rdx), .alu .add .r11 (.imm 1792), .mov32 .r10 (.imm 16)]) s fun s' =>
    Keep [.r10, .r11] s s' ∧ s'.xmm = s.xmm ∧ s'.mem = s.mem ∧ s'.gpr .r11 = s.gpr .rdx + BitVec.ofNat 64 1792 ∧ s'.gpr .r10 = BitVec.ofNat 64 16 := by
  vrund [show BitVec.signExtend 64 (1792 : BitVec 32) = BitVec.ofNat 64 1792 from rfl]
  exact ⟨fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hr, ite_false], rfl, rfl⟩

theorem byte0 (i : Nat) : byte 0 i = 0 := by
  simp only [byte]; exact BitVec.extractLsb'_zero ..

theorem cntInit_ok (σ : State) : WP isa (.block cntInit) σ fun s => Cb σ 0 s ∧ s.gpr .r10 = BitVec.ofNat 64 16 := by
  refine WP.block_cons_iff.mpr ⟨σ.setReg .rax (σ.syms cntTbl), by simp only [exec], ?_⟩
  refine vtbl_ok (o := 0) (.inl rfl) rfl fun s1 ⟨v1, o1, y1⟩ => vtbl_ok (o := 32) (.inr rfl) (by rw [o1.gpr, y1]; rfl) fun s2 ⟨v2, o2, _⟩ =>
    vb_ok _ _ _ _ fun s3 ⟨v3, o3⟩ => WP.mono (ptr0_ok s3) fun s4 ⟨k, hx, hm, h11, h10⟩ => ?_
  have o := (o1.trans o2).trans o3
  have k3 : Keep [.rax] σ s3 := ⟨fun r hr => by rw [o.gpr]; exact RegUpd.gpr_setReg_of_ne _ _ (by simpa using hr), o.rd, o.wr⟩
  have hk := k3.trans k
  refine ⟨⟨hk.mono (by decide), ?_, ?_, ?_, ?_, fun e he => ?_, fun j hj => absurd hj (Nat.not_lt_zero j), ?_⟩, h10⟩
  · rw [hk.gpr (by decide)]; exact (add_ofNat_zero _).symm
  · rw [h11, k3.gpr (by decide)]
  · rw [hx, zx o3 (by decide), zx o2 (by decide), v1]; rfl
  · rw [hx, zx o3 (by decide), v2]; rfl
  · rw [hx, v3, show VBinOp.vpxor.sse.eval (s2.xmm .xmm6) (s2.xmm .xmm6) = s2.xmm .xmm6 ^^^ s2.xmm .xmm6 from rfl, BitVec.xor_self]
    exact byte0 e
  · rw [hm, o.mem]; exact Frame.refl _ _

theorem cntSum_ok (hp : wnK.pre σ) {s : State} (h : Cb σ 0 s ∧ s.gpr .r10 = BitVec.ofNat 64 16) : WP isa (.loop (.block cntBody) .ne) s (Cb σ 16) :=
  wp_countdown (cnt := .r10) (by decide) (by decide) (fun i s => Cb σ i s) (fun _ hi _ hu _ => cntBody_ok hp hi hu) (fun _ hu => hu) h.1 h.2

/-! ## The values -/

private theorem toInt_sub_small {p q : BitVec 32} (hp : p.toNat ≤ 1000) (hq : q.toNat ≤ 1000) :
    (p - q).toInt = (p.toNat : Int) - q.toNat := by
  rw [BitVec.toInt_sub, BitVec.toInt_eq_toNat_of_lt (by omega_using [hp]), BitVec.toInt_eq_toNat_of_lt (by omega_using [hq])]
  exact Int.bmod_eq_of_le (by omega_using [hq]) (by omega_using [hp])

private theorem setWidth_sub_32 (x y : BitVec 64) : (x - y).setWidth 32 = x.setWidth 32 - y.setWidth 32 := by
  rw [BitVec.sub_eq_add_neg, BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_neg_of_le (by decide), ← BitVec.sub_eq_add_neg]

/-- The sums of `cntPut`. -/
theorem cnt_val {x : BitVec 32} {K B T : BitVec 64} {f : Nat} (hx : x.toNat ≤ 60) (hf : T.toNat = x.toNat + f) (hT : T.toNat ≤ 60) (hK : K.toNat ≤ 7) (hB : B.toNat ≤ 1000) :
    (x * K.setWidth 32 - B.setWidth 32).toInt = (K.toNat * x.toNat : Nat) - (B.toNat : Int) ∧
    ((T * K - B - B).setWidth 32 - (x * K.setWidth 32 - B.setWidth 32)).toInt = (K.toNat * f : Nat) - (B.toNat : Int) := by
  have p1 : K.toNat * x.toNat ≤ 7 * 60 := Nat.mul_le_mul hK hx
  have p2 : K.toNat * f ≤ 7 * 60 := Nat.mul_le_mul hK (by omega_using [hf, hT])
  have p3 : T.toNat * K.toNat = K.toNat * x.toNat + K.toNat * f := by rw [hf, Nat.mul_comm, Nat.mul_add]
  have e1 : (x * K.setWidth 32).toNat = K.toNat * x.toNat := by
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show K.toNat < 2 ^ 32 by omega_using [hK]), Nat.mul_comm]
    exact Nat.mod_eq_of_lt (by omega_using [p1])
  have e2 : (T * K).toNat = K.toNat * x.toNat + K.toNat * f := by
    rw [BitVec.toNat_mul, p3]
    exact Nat.mod_eq_of_lt (by omega_using [p1, p2])
  generalize x * K.setWidth 32 = u at e1 ⊢
  generalize T * K = v at e2 ⊢
  generalize K.toNat * x.toNat = a at *
  generalize K.toNat * f = b at *
  have eB : (B.setWidth 32).toNat = B.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega_using [hB])
  have ev : v.setWidth 32 = u + BitVec.ofNat 32 b := by
    refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, e1, e2, Nat.add_mod_mod]
  have eb : (BitVec.ofNat 32 b).toNat = b := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega_using [p2])
  constructor
  · rw [toInt_sub_small (by omega_using [e1, p1]) (by omega_using [eB, hB]), e1, eB]
  · rw [setWidth_sub_32, setWidth_sub_32, ev]
    generalize B.setWidth 32 = B' at eB ⊢
    rw [show u + BitVec.ofNat 32 b - B' - B' - (u - B') = BitVec.ofNat 32 b - B' from
      calc _ = BitVec.ofNat 32 b + -B' + ((-u + u) + (-B' + B')) := by
            simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
        _ = _ := by rw [BitVec.add_left_neg, BitVec.add_left_neg, BitVec.add_zero, BitVec.add_zero, ← BitVec.sub_eq_add_neg],
      toInt_sub_small (by omega_using [eb, p2]) (by omega_using [eB, hB]), eb, eB]

/-! ## Before the counts are written -/

/-- What `cntPuts` reads, with `m` times 64 coefficients written. -/
structure Pu (σ : State) (m : Nat) (s : State) : Prop where
  keep : Keep [.rax, .rcx, .rdi, .rdx, .r10, .r11] σ s
  rdi : s.gpr .rdi = σ.gpr .rdi + BitVec.ofNat 64 1024
  rdx : s.gpr .rdx = coeffAddr (σ.gpr .rdx) (64 * m)
  r11 : s.gpr .r11 = σ.gpr .rdx + BitVec.ofNat 64 (1792 + 64 * m)
  x6 : ∀ l < 4, ∀ i < 16, byte (s.zlane .xmm6 l) i = BitVec.ofNat 8 (ones (chalOf σ.mem (σ.gpr .rdi)))
  x4 : ∀ e < 16, s.zdword .xmm4 e = (σ.gpr .r8).setWidth 32
  x5 : ∀ e < 16, s.zdword .xmm5 e = (σ.gpr .r9).setWidth 32
  x7 : ∀ e < 16, s.zdword .xmm7 e = (σ.gpr .rcx * σ.gpr .r8 - σ.gpr .r9 - σ.gpr .r9).setWidth 32
  x8 : ∀ l < 4, s.zlane .xmm8 l = tl 9 l
  rows : ∀ u < 4, ∀ l < 4, s.zlane ([XReg.xmm9, .xmm10, .xmm11, .xmm12].getD u .xmm9) l = tl u l
  src : ∀ j, 64 * m ≤ j → j < 256 → s.mem (σ.gpr .rdx + BitVec.ofNat 64 (1792 + j)) = Sx σ (j + 1)
  dst : ∀ j < 64 * m, (coeffAt s.mem (σ.gpr .rdx) j).toInt = ((σ.gpr .r8).toNat * negs (chalOf σ.mem (σ.gpr .rdi)) j : Nat) - ((σ.gpr .r9).toNat : Int) ∧
    (coeffAt s.mem (σ.gpr .rdx) (256 + j)).toInt = ((σ.gpr .r8).toNat * flips (chalOf σ.mem (σ.gpr .rdi)) j 256 : Nat) - ((σ.gpr .r9).toNat : Int)
  fr : Frame [⟨σ.gpr .rdx, 2048⟩] σ.mem s.mem

/-- `zall`. -/
theorem zall_ok {is : List Instr} {s : State} {Q : State → Prop} (d : XReg) (r : Reg)
    (k : ∀ s', (∀ l < 4, ∀ e < 4, dword (s'.zlane d l) e = (s.gpr r).setWidth 32) ∧ ZOnly [d] s s' → WP isa (.block is) s' Q) :
    WP isa (.block (zall d r ++ is)) s Q := by
  refine WP.block_cons_iff.mpr ⟨s.setV .l128 d ((0 : BitVec 64) ++ s.gpr r) 0, by simp only [exec, VOp.exec],
    WP.block_cons_iff.mpr ⟨(ZOp.vpbroadcastq d d).exec (s.setV .l128 d ((0 : BitVec 64) ++ s.gpr r) 0), by simp only [exec],
    WP.block_cons_iff.mpr ⟨(ZOp.vpshufd d d 0).exec ((ZOp.vpbroadcastq d d).exec (s.setV .l128 d ((0 : BitVec 64) ++ s.gpr r) 0)), by simp only [exec], k _ ⟨fun l hl e he => ?_, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun x hx l hl => ?_⟩⟩⟩⟩⟩
  · rw [zlane_vpshufd _ _ _ _ _ hl, ifp rfl, zlane_vpbroadcastq _ _ _ _ hl, ifp rfl, RegUpd.xmm_setV, ifp rfl]
    have q0 : ∀ w : BitVec 64, qword ((0 : BitVec 64) ++ w) 0 = w := fun w => qword_app0 _ _
    have e1 : ∀ w : BitVec 64, dword (w ++ w) 0 = w.setWidth 32 := fun w => by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [dword, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
      rw [BitVec.getLsbD_append, ifp (by omega_using [hi]), BitVec.getLsbD_setWidth]
      simp [hi]
    rw [q0, show ∀ a : BitVec 128, shufDwords a 0 = ofDwords (dword a 0) (dword a 0) (dword a 0) (dword a 0) from fun _ => rfl, T0.dword_rep _ he, e1]
  · rw [zlane_vpshufd _ _ _ _ _ hl, ifn (by simpa using hx), zlane_vpbroadcastq _ _ _ _ hl, ifn (by simpa using hx),
      State.zlane_setV128 _ _ _ _ _ hl, ifn (by simpa using hx)]

/-- A byte everywhere. -/
theorem ones4 : ∀ p < 64, ∀ d < 4, (BitVec.ofNat 32 (p * 0x01010101)).extractLsb' (8 * d) 8 = BitVec.ofNat 8 p := by decide +kernel

/-- A general block from the values it writes. -/
theorem sum0_ok (s : State) : WP isa (.block [.vmovqR .rax .xmm6, .mov .r10 (.reg .rcx), .alu .sub .r10 (.reg .rax), .alu .and .r10 (.imm 255),
    .shift .shr .r10 1, .mov32 .rax (.imm 0x01010101), .imul .r10 .rax]) s fun s' => Gz [.rax, .r10] s s' ∧
      s'.gpr .r10 = (((s.gpr .rcx - qword (s.xmm .xmm6) 0) &&& 255#64) >>> 1) * 0x01010101#64 := by
  vrund [execShift, execImul, BitVec.ofInt_mul, BitVec.ofInt_toInt, show BitVec.signExtend 64 (255 : BitVec 32) = 255#64 from rfl]
  refine ⟨⟨⟨fun r hr => ?_, rfl, rfl⟩, rfl, fun _ _ => rfl⟩, congrArg (HMul.hMul _) (by decide)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hr, ite_false]

theorem sum1_ok (s : State) : WP isa (.block [.imul .rcx .r8, .alu .sub .rcx (.reg .r9), .alu .sub .rcx (.reg .r9)]) s fun s' => Gz [.rcx] s s' ∧
    s'.gpr .rcx = s.gpr .rcx * s.gpr .r8 - s.gpr .r9 - s.gpr .r9 := by
  vrund [execImul, BitVec.ofInt_mul, BitVec.ofInt_toInt]
  exact Gz.of (by gonlyd) rfl rfl

theorem sum2_ok (s : State) : WP isa (.block [.alu .sub .r11 (.imm 256), .mov32 .r10 (.imm 4)]) s fun s' => Gz [.r10, .r11] s s' ∧
    s'.gpr .r11 = s.gpr .r11 - BitVec.ofNat 64 256 ∧ s'.gpr .r10 = BitVec.ofNat 64 4 := by
  vrund [show BitVec.signExtend 64 (256 : BitVec 32) = BitVec.ofNat 64 256 from rfl]
  exact Gz.of (by gonlyd) rfl rfl

theorem cntMid_ok (hp : wnK.pre σ) {s : State} (h : Cb σ 16 s) : WP isa (.block cntMid) s fun s' => Pu σ 0 s' ∧ s'.gpr .r10 = BitVec.ofNat 64 4 := by
  have hC := hp.2.2.2.2.2.2.2
  have r8 : s.gpr .r8 = σ.gpr .r8 := h.keep.gpr (by decide)
  have r9 : s.gpr .r9 = σ.gpr .r9 := h.keep.gpr (by decide)
  have rc : s.gpr .rcx = σ.gpr .rcx := h.keep.gpr (by decide)
  rw [cntMid, WP.block_append_iff]
  refine WP.mono (sum0_ok s) fun s1 ⟨g1, v1⟩ => zall_ok _ _ fun s2 ⟨v2, o2⟩ => zall_ok _ _ fun s3 ⟨v3, o3⟩ => zall_ok _ _ fun s4 ⟨v4, o4⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (sum1_ok s4) fun s5 ⟨g5, v5⟩ => zall_ok _ _ fun s6 ⟨v6, o6⟩ => lea_ok _ fun s7 g7 e7 => trow_ok (by decide) e7 fun s8 ⟨v8, o8, y8⟩ =>
    trow_ok (by decide) (by rw [o8.gpr, e7, y8]) fun s9 ⟨v9, o9, y9⟩ => trow_ok (by decide) (by rw [o9.gpr, o8.gpr, e7, y9, y8]) fun s10 ⟨v10, o10, y10⟩ =>
    trow_ok (by decide) (by rw [o10.gpr, o9.gpr, o8.gpr, e7, y10, y9, y8]) fun s11 ⟨v11, o11, y11⟩ =>
    trow_ok (by decide) (by rw [o11.gpr, o10.gpr, o9.gpr, o8.gpr, e7, y11, y10, y9, y8]) fun s12 ⟨v12, o12, _⟩ =>
    WP.mono (sum2_ok s12) fun s13 ⟨g13, v13, c13⟩ => ?_
  have zk {rs : List XReg} {x y : State} (o : ZOnly rs x y) : Keep [] x y := ⟨fun r _ => congrFun o.gpr r, o.rd, o.wr⟩
  have k4 := ((g1.keep.trans (zk o2)).trans (zk o3)).trans (zk o4)
  have k6 := (k4.trans g5.keep).trans (zk o6)
  have oo := (((o8.trans o9).trans o10).trans o11).trans o12
  have k12 := (k6.trans g7.keep).trans (zk oo)
  have k13 := k12.trans g13.keep
  have m13 : s13.mem = s.mem := by rw [g13.mem, oo.mem, g7.mem, o6.mem, g5.mem, o4.mem, o3.mem, o2.mem, g1.mem]
  have l13 (r : XReg) (hr : r ∉ [XReg.xmm8, .xmm9, .xmm10, .xmm11, .xmm12]) (l : Nat) (hl : l < 4) : s13.zlane r l = s6.zlane r l := by
    rw [g13.zlane, oo.lane r hr l hl, g7.zlane]
  have hs : ((s.gpr .rcx - qword (s.xmm .xmm6) 0) &&& 255#64) >>> 1 = BitVec.ofNat 64 (ones (chalOf σ.mem (σ.gpr .rdi))) := by
    have e := ones_byte (chalOf σ.mem (σ.gpr .rdi)) hC.tau (by rw [hC.tau]; exact hC.chal.len) (x := qword (s.xmm .xmm6) 0) (by
      refine Eq.trans ?_ (h.x6 0 (by decide))
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [byte, qword, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add, Nat.mul_zero, decide_eq_true (show i < 64 by omega_using [hi])])
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at e
    rw [rc, ← e, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have ho : ones (chalOf σ.mem (σ.gpr .rdi)) ≤ 60 := Nat.le_trans (flips_le _ _ _) hC.chal.len
  refine ⟨⟨(h.keep.trans k13).mono (by decide), ?_, ?_, ?_, fun l hl i hi => ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_, fun l hl => ?_, fun u hu l hl => ?_,
    fun j _ hj => ?_, fun j hj => absurd hj (Nat.not_lt_zero j), ?_⟩, c13⟩
  · rw [k13.gpr (by decide), h.rdi]
  · rw [k13.gpr (by decide), h.keep.gpr (by decide)]; exact (add_ofNat_zero _).symm
  · rw [v13, k12.gpr (by decide), h.r11, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  · rw [l13 _ (by decide) l hl, o6.lane _ (by decide) l hl, g5.zlane, o4.lane _ (by decide) l hl, o3.lane _ (by decide) l hl]
    have e : i = 4 * (i / 4) + i % 4 := (Nat.div_add_mod i 4).symm
    rw [e, byte_dword _ (Nat.mod_lt _ (by decide)), v2 l hl _ (by omega_using [hi]), v1, hs, ← ones4 _ (by omega_using [ho]) (i % 4) (Nat.mod_lt _ (by decide))]
    refine congrArg (BitVec.extractLsb' _ _) (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.toNat_setWidth, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega_using [ho]
  · rw [State.zdword, l13 _ (by decide) _ (by omega_using [he]), o6.lane _ (by decide) _ (by omega_using [he]), g5.zlane, o4.lane _ (by decide) _ (by omega_using [he]),
      v3 _ (by omega_using [he]) _ (Nat.mod_lt _ (by decide)), o2.gpr, g1.keep.gpr (by decide), r8]
  · rw [State.zdword, l13 _ (by decide) _ (by omega_using [he]), o6.lane _ (by decide) _ (by omega_using [he]), g5.zlane,
      v4 _ (by omega_using [he]) _ (Nat.mod_lt _ (by decide)), o3.gpr, o2.gpr, g1.keep.gpr (by decide), r9]
  · rw [State.zdword, l13 _ (by decide) _ (by omega_using [he]), v6 _ (by omega_using [he]) _ (Nat.mod_lt _ (by decide)), v5, k4.gpr (by decide), k4.gpr (by decide),
      k4.gpr (by decide), r8, r9, rc]
  · rw [g13.zlane, o12.lane _ (by decide) l hl, o11.lane _ (by decide) l hl, o10.lane _ (by decide) l hl, o9.lane _ (by decide) l hl, v8 l hl]
  · rw [g13.zlane]
    rcases (by omega_using [hu] : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3) with rfl | rfl | rfl | rfl
    · exact (o12.lane .xmm9 (by decide) l hl).trans ((o11.lane .xmm9 (by decide) l hl).trans ((o10.lane .xmm9 (by decide) l hl).trans (v9 l hl)))
    · exact (o12.lane .xmm10 (by decide) l hl).trans ((o11.lane .xmm10 (by decide) l hl).trans (v10 l hl))
    · exact (o12.lane .xmm11 (by decide) l hl).trans (v11 l hl)
    · exact v12 l hl
  · rw [m13]; exact h.mem j hj
  · rw [m13]; exact h.fr

/-! ## Writing them -/

theorem coeffAt_write512R (m : Mem) (p : Addr) {j : Nat} (hj : j < 32) (x : BitVec 512) {i : Nat} (hi : i < 512) :
    coeffAt (m.writeW (coeffAddr p (16 * j)) x) p i = if i / 16 = j then x.extractLsb' (32 * (i % 16)) 32 else coeffAt m p i := by
  split
  · rename_i h
    rw [coeffAt_eq, show coeffAddr p i = coeffAddr p (16 * j) + BitVec.ofNat 64 (4 * (i % 16)) by
      rw [coeffAddr_add, show 16 * j + i % 16 = i by omega_using [h]]]
    rw [show 32 * (i % 16) = 8 * (4 * (i % 16)) by omega_using []]
    exact readW_writeW_inside (k := 4 * (i % 16)) (n := 4) _ _ _ (by omega_using []) (by decide)
  · exact Mem.readW_writeW_sep (Offset.sep p (by omega_arith) (by omega_using [hi]) (by omega_using [hj])) (by decide)

theorem byte512 (m : Mem) (p : Addr) (v : BitVec 512) {a b : Nat} (h : b < a ∨ a + 64 ≤ b) (ha : a ≤ 2048) (hb : b ≤ 2048) :
    (m.writeW (p + BitVec.ofNat 64 a) v) (p + BitVec.ofNat 64 b) = m (p + BitVec.ofNat 64 b) := by
  have e : 64 ≤ (p + BitVec.ofNat 64 b - (p + BitVec.ofNat 64 a)).toNat := by
    rw [show p + BitVec.ofNat 64 b - (p + BitVec.ofNat 64 a) = BitVec.ofNat 64 b - BitVec.ofNat 64 a by
      rw [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.add_assoc _ (-p), BitVec.add_comm _ (-p),
        BitVec.add_assoc (-p), ← BitVec.add_assoc p, BitVec.add_right_neg, BitVec.zero_add], BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega_using [h, ha, hb]
  simp only [Mem.writeW, Mem.write, show ¬(p + BitVec.ofNat 64 b - (p + BitVec.ofNat 64 a)).toNat < 512 / 8 by omega_using [e], ite_false]

theorem zst_ok {is : List Instr} {s : State} {Q : State → Prop} {r : XReg} {m : MemOp} (hr : InRegions s.wr (s.ea m) 64)
    (k : ∀ s', s'.mem = s.mem.writeW (s.ea m) (s.zmm r) ∧ (∀ r l, s'.zlane r l = s.zlane r l) ∧ Keep [] s s' → WP isa (.block is) s' Q) :
    WP isa (.block (.vmovdqu32Store m r :: is)) s Q :=
  WP.block_cons_iff.mpr ⟨s.setMem (s.mem.writeW (s.ea m) (s.zmm r)), by
    simp only [exec, State.store512_eq]; exact ifp hr _ _, k _ ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩⟩

theorem zmm_dw (s : State) (r : XReg) {e : Nat} (he : e < 16) : (s.zmm r).extractLsb' (32 * e) 32 = s.zdword r e := by
  rw [State.zdword, ← State.zmm_extract s r (by omega_using [he]) (by omega_using []), show 8 * (16 * (e / 4) + 4 * (e % 4)) = 32 * e by omega_using []]

/-- The bytes `F` in `xmm0`, in order for the byte shuffles. -/
def Od0 (F : Nat → Nat) (s : State) : Prop := ∀ u < 4, ∀ l < 4, ∀ d < 4, (byte (s.zlane .xmm0 l) (4 * u + d)).toNat = F (16 * u + (4 * l + d))

theorem ord0_ok {F : Nat → Nat} {s : State} (h8 : ∀ l < 4, s.zlane .xmm8 l = tl 9 l) (h : ∀ l < 4, ∀ i < 16, (byte (s.zlane .xmm0 l) i).toNat = F (16 * l + i)) :
    WP isa (.block [.zop (.vpermt2d .xmm0 .xmm8 .xmm0)]) s fun s' => Od0 F s' ∧ ZOnly [.xmm0] s s' := by
  have o : ZOnly [.xmm0] s ((ZOp.vpermt2d .xmm0 .xmm8 .xmm0).exec s) := (setZ_ok s _ fun i =>
    ofDwords (s.perm2Dword .xmm0 .xmm8 .xmm0 (4 * i)) (s.perm2Dword .xmm0 .xmm8 .xmm0 (4 * i + 1))
      (s.perm2Dword .xmm0 .xmm8 .xmm0 (4 * i + 2)) (s.perm2Dword .xmm0 .xmm8 .xmm0 (4 * i + 3))).2
  refine WP.block_cons_iff.mpr ⟨_, by simp only [exec], WP.block_nil ⟨fun u hu l hl d hd => ?_, o⟩⟩
  have hv := (upd_perm s .xmm0 .xmm8 .xmm0).val (4 * l + u) (by omega_using [hl, hu])
  rw [State.zdword, show (4 * l + u) / 4 = l by omega_using [hu], show (4 * l + u) % 4 = u by omega_using [hu],
    perm_get (k := 4 * u + l) (by rw [State.zdword, h8 _ (by omega_using [hl, hu]), row9 _ (by omega_using [hl, hu])]; omega_using [hu]),
    ifp (by omega_using [hu, hl]), State.zdword, show (4 * u + l) / 4 = u by omega_using [hl], show (4 * u + l) % 4 = l by omega_using [hl]] at hv
  rw [byte_dword _ hd, hv, ← byte_dword _ hd, h u hu _ (by omega_using [hl, hd])]

/-- What is written for coefficient `j`. -/
def Dv (σ : State) (m : Mem) (j : Nat) : Prop :=
  (coeffAt m (σ.gpr .rdx) j).toInt = ((σ.gpr .r8).toNat * negs (chalOf σ.mem (σ.gpr .rdi)) j : Nat) - ((σ.gpr .r9).toNat : Int) ∧
    (coeffAt m (σ.gpr .rdx) (256 + j)).toInt = ((σ.gpr .r8).toNat * flips (chalOf σ.mem (σ.gpr .rdi)) j 256 : Nat) - ((σ.gpr .r9).toNat : Int)

/-- After `u` of the four `cntPut`, from `s₀`. -/
structure Pw (σ : State) (m u : Nat) (s₀ s : State) : Prop where
  lane : ∀ r, r ≠ .xmm1 → ∀ l < 4, s.zlane r l = s₀.zlane r l
  keep : Keep [] s₀ s
  src : ∀ j, 64 * (m + 1) ≤ j → j < 256 → s.mem (σ.gpr .rdx + BitVec.ofNat 64 (1792 + j)) = Sx σ (j + 1)
  dst : ∀ j < 64 * m + 16 * u, Dv σ s.mem j
  fr : Frame [⟨σ.gpr .rdx, 2048⟩] σ.mem s.mem

theorem cntPut_ok (hp : wnK.pre σ) {m u : Nat} (hm : m < 4) (hu : u < 4) {sel : XReg} (hsel : sel = [XReg.xmm9, .xmm10, .xmm11, .xmm12].getD u .xmm9)
    {s₀ s : State} (h0 : Pu σ m s₀) (hO : Od0 (fun e => negs (chalOf σ.mem (σ.gpr .rdi)) (64 * m + e)) s₀) (h : Pw σ m u s₀ s) :
    WP isa (.block (cntPut sel (64 * u))) s (Pw σ m (u + 1) s₀) := by
  have hC := hp.2.2.2.2.2.2.2
  have hsel1 : sel ≠ .xmm1 := by rw [hsel]; exact (by decide : ∀ u < 4, [XReg.xmm9, .xmm10, .xmm11, .xmm12].getD u .xmm9 ≠ .xmm1) u hu
  have hrow : ∀ l < 4, s.zlane sel l = tl u l := fun l hl => by rw [h.lane _ hsel1 l hl, hsel]; exact h0.rows u hu l hl
  have hrdx : s.gpr .rdx = coeffAddr (σ.gpr .rdx) (64 * m) := by rw [h.keep.gpr (by decide)]; exact h0.rdx
  have hlen : (σ.gpr .rcx).toNat ≤ 60 := by rw [hC.tau]; exact hC.chal.len
  have hreg (J : Nat) (hJ : J < 32) : InRegions σ.wr (coeffAddr (σ.gpr .rdx) (16 * J)) 64 :=
    ⟨⟨σ.gpr .rdx, 2048⟩, by rw [hp.2.1]; simp, Offset.contains_base _ (by omega_using [hJ]) (by omega_using [hJ])⟩
  have hwr : s.wr = σ.wr := h.keep.2.2.trans h0.keep.2.2
  refine zb_ok .vpshufb _ _ _ fun s1 ⟨v1, o1⟩ => ?_
  have n1 : ∀ e < 16, (s1.zdword .xmm1 e).toNat = negs (chalOf σ.mem (σ.gpr .rdi)) (64 * m + 16 * u + e) := fun e he => by
    rw [State.zdword, v1 _ (by omega_using [he]), hrow _ (by omega_using [he]), show ZBinOp.vpshufb.sse = .pshufb from rfl,
      dword_sel _ hu (by omega_using [he]) (Nat.mod_lt _ (by decide)), h.lane _ (by decide) _ (by omega_using [he]), hO u hu _ (by omega_using [he]) _ (Nat.mod_lt _ (by decide))]
    exact congrArg (negs _) (by omega_using [])
  have z1 (r : XReg) (hr : r ≠ .xmm1) : ∀ e < 16, s1.zdword r e = s₀.zdword r e := fun e he => by
    rw [zOnly_zd o1 (by simpa using hr) e he, State.zdword, State.zdword, h.lane r hr _ (by omega_using [he])]
  refine wp_zop (upd_mulld s1 .xmm1 .xmm1 .xmm4) fun s2 u2 => wp_zop (upd_subd s2 .xmm1 .xmm1 .xmm5) fun s3 u3 => ?_
  have g3 : s3.gpr = s.gpr := u3.gpr.trans (u2.gpr.trans o1.gpr)
  have m3 : s3.mem = s.mem := u3.mem.trans (u2.mem.trans o1.mem)
  have w3 : s3.wr = σ.wr := (u3.wr.trans (u2.wr.trans o1.wr)).trans hwr
  have a1 : s3.ea (at_ .rdx (64 * u)) = coeffAddr (σ.gpr .rdx) (16 * (4 * m + u)) := by
    rw [ea_atD, g3, hrdx, show 64 * u = 4 * (16 * u) by omega_using [], coeffAddr_add]; exact congrArg _ (by omega_using [])
  refine zst_ok (by rw [w3, a1]; exact hreg _ (by omega_using [hm, hu])) fun s4 ⟨m4, l4, k4⟩ => ?_
  refine wp_zop (upd_subd s4 .xmm1 .xmm7 .xmm1) fun s5 u5 => ?_
  have g5 : s5.gpr = s.gpr := u5.gpr.trans ((funext fun r => k4.gpr (List.not_mem_nil)).trans g3)
  have a2 : s5.ea (at_ .rdx (64 * u + 1024)) = coeffAddr (σ.gpr .rdx) (16 * (4 * m + u + 16)) := by
    rw [ea_atD, g5, hrdx, show 64 * u + 1024 = 4 * (16 * u + 256) by omega_using [], coeffAddr_add]; exact congrArg _ (by omega_using [])
  refine zst_ok (by rw [u5.wr, k4.2.2, w3, a2]; exact hreg _ (by omega_using [hm, hu])) fun s6 ⟨m6, l6, k6⟩ => WP.block_nil ?_
  have m5 : s6.mem = (s.mem.writeW (coeffAddr (σ.gpr .rdx) (16 * (4 * m + u))) (s3.zmm .xmm1)).writeW (coeffAddr (σ.gpr .rdx) (16 * (4 * m + u + 16))) (s5.zmm .xmm1) := by
    rw [m6, a2, u5.mem, m4, a1, m3]
  have zd4 (r : XReg) (e : Nat) : s4.zdword r e = s3.zdword r e := by rw [State.zdword, State.zdword, l4]
  have val : ∀ e < 16, (s3.zdword .xmm1 e).toInt = ((σ.gpr .r8).toNat * negs (chalOf σ.mem (σ.gpr .rdi)) (64 * m + 16 * u + e) : Nat) - ((σ.gpr .r9).toNat : Int) ∧
      (s5.zdword .xmm1 e).toInt = ((σ.gpr .r8).toNat * flips (chalOf σ.mem (σ.gpr .rdi)) (64 * m + 16 * u + e) 256 : Nat) - ((σ.gpr .r9).toNat : Int) := fun e he => by
    have hf := flips_le (chalOf σ.mem (σ.gpr .rdi)) (64 * m + 16 * u + e) 256
    have hc := cnt_val (x := s1.zdword .xmm1 e) (K := σ.gpr .r8) (B := σ.gpr .r9) (T := σ.gpr .rcx) (f := flips (chalOf σ.mem (σ.gpr .rdi)) (64 * m + 16 * u + e) 256)
      (by rw [n1 e he]; exact Nat.le_trans (Nat.sub_le _ _) hC.chal.len) (by rw [n1 e he, hC.tau]; exact (Nat.sub_add_cancel hf).symm) hlen hC.k hC.bias
    have e3 : s3.zdword .xmm1 e = s1.zdword .xmm1 e * (σ.gpr .r8).setWidth 32 - (σ.gpr .r9).setWidth 32 := by
      rw [u3.val e he, u2.val e he, u2.other _ (by decide) e he, z1 .xmm4 (by decide) e he, z1 .xmm5 (by decide) e he, h0.x4 e he, h0.x5 e he]
    refine ⟨by rw [e3, hc.1, n1 e he], ?_⟩
    rw [u5.val e he, zd4, zd4, e3, u3.other _ (by decide) e he, u2.other _ (by decide) e he, z1 .xmm7 (by decide) e he, h0.x7 e he]
    exact hc.2
  refine ⟨fun r hr l hl => ?_, ?_, fun j h1 h2 => ?_, fun j hj => ?_, ?_⟩
  · have hr' : r ∉ [XReg.xmm1] := by simpa using hr
    rw [l6, zlane_ext (u5.other r hr) l hl, l4, zlane_ext (u3.other r hr) l hl, zlane_ext (u2.other r hr) l hl, o1.lane r hr' l hl, h.lane r hr l hl]
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · rw [k6.1 r hr, g5, h.keep.1 r hr]
    · rw [k6.2.1, u5.rd, k4.2.1, u3.rd, u2.rd, o1.rd, h.keep.2.1]
    · rw [k6.2.2, u5.wr, k4.2.2, u3.wr, u2.wr, o1.wr, h.keep.2.2]
  · rw [m5, coeffAddr, coeffAddr, byte512 _ _ _ (by omega_using [h1, h2, hu]) (by omega_using [hm, hu]) (by omega_using [h2]),
      byte512 _ _ _ (by omega_using [h1, h2, hu]) (by omega_using [hm, hu]) (by omega_using [h2])]
    exact h.src j h1 h2
  · have hj' : j < 256 := by omega_using [hj, hm, hu]
    simp only [Dv, m5]
    rw [coeffAt_write512R _ _ (by omega_using [hm, hu]) _ (by omega_using [hj']), coeffAt_write512R _ _ (by omega_using [hm, hu]) _ (by omega_using [hj']),
      coeffAt_write512R _ _ (by omega_using [hm, hu]) _ (by omega_using [hj']), coeffAt_write512R _ _ (by omega_using [hm, hu]) _ (by omega_using [hj']),
      ifn (show ¬j / 16 = 4 * m + u + 16 by omega_using [hj'])]
    by_cases c : j / 16 = 4 * m + u
    · have v := val (j % 16) (Nat.mod_lt _ (by decide))
      rw [show 64 * m + 16 * u + j % 16 = j by omega_using [c]] at v
      rw [ifp c, ifp (show (256 + j) / 16 = 4 * m + u + 16 by omega_using [c]), zmm_dw _ _ (Nat.mod_lt _ (by decide)), zmm_dw _ _ (Nat.mod_lt _ (by decide)),
        show (256 + j) % 16 = j % 16 by omega_using []]
      exact v
    · rw [ifn c, ifn (show ¬(256 + j) / 16 = 4 * m + u + 16 by omega_using [c]), ifn (show ¬(256 + j) / 16 = 4 * m + u by omega_using [hj', hj, hm, hu])]
      exact h.dst j (by omega_using [hj, c])
  · rw [m5]
    exact (h.fr.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using [hm, hu]) (by omega_using [hm, hu]))).writeW (List.mem_singleton_self _) _
      (Offset.contains_base _ (by omega_using [hm, hu]) (by omega_using [hm, hu]))

theorem byte_addb (a b : BitVec 128) {i : Nat} (hi : i < 16) : byte (XBinOp.eval .paddb a b) i = byte a i + byte b i := by
  rw [show XBinOp.eval .paddb a b = ofBytes (fun i => byte a i + byte b i) from rfl, byte_ofBytes _ hi]

theorem ptr1_ok (s : State) : WP isa (.block [.alu .add .r11 (.imm 64), .alu .add .rdx (.imm 256), .alu .sub .r10 (.imm 1)]) s fun s' => Gz [.r11, .rdx, .r10] s s' ∧
    s'.gpr .r11 = s.gpr .r11 + BitVec.ofNat 64 64 ∧ s'.gpr .rdx = s.gpr .rdx + BitVec.ofNat 64 256 ∧ s'.gpr .r10 = s.gpr .r10 - 1 ∧ s'.zf = some (s.gpr .r10 - 1 == 0) := by
  vrund [show BitVec.signExtend 64 (256 : BitVec 32) = BitVec.ofNat 64 256 from rfl, show BitVec.signExtend 64 (64 : BitVec 32) = BitVec.ofNat 64 64 from rfl]
  exact Gz.of (by gonlyd) rfl rfl

theorem cntPuts_ok (hp : wnK.pre σ) {m : Nat} (hm : m < 4) {s : State} (h : Pu σ m s) : WP isa (.block cntPuts) s fun s' =>
    Pu σ (m + 1) s' ∧ s'.gpr .r10 = s.gpr .r10 - 1 ∧ s'.zf = some (s.gpr .r10 - 1 == 0) := by
  have hC := hp.2.2.2.2.2.2.2
  have ho : ones (chalOf σ.mem (σ.gpr .rdi)) ≤ 60 := Nat.le_trans (flips_le _ _ _) hC.chal.len
  have a0 : s.ea (at_ .r11 0) = σ.gpr .rdx + BitVec.ofNat 64 (1792 + 64 * m) := by rw [ea_atD, h.r11]; exact add_ofNat_zero _
  refine zld_ok ⟨⟨σ.gpr .rdx, 2048⟩, by rw [h.keep.2.2, hp.2.1]; simp, by
    rw [a0]; exact Offset.contains_base _ (by omega_using [hm]) (by omega_using [hm])⟩ fun s1 ⟨v1, o1⟩ => zb_ok .vpaddb _ _ _ fun s2 ⟨v2, o2⟩ => ?_
  have x6 : ∀ l < 4, s1.zlane .xmm6 l = s.zlane .xmm6 l := o1.lane _ (by decide)
  have b2 : ∀ l < 4, ∀ i < 16, (byte (s2.zlane .xmm0 l) i).toNat = negs (chalOf σ.mem (σ.gpr .rdi)) (64 * m + (16 * l + i)) := fun l hl i hi => by
    have hj : 64 * m + (16 * l + i) < 256 := by omega_using [hm, hl, hi]
    have e : byte (s2.zlane .xmm0 l) i = BitVec.ofNat 8 (negs (chalOf σ.mem (σ.gpr .rdi)) (64 * m + (16 * l + i))) := by
      rw [v2 l hl, x6 l hl, v1 l hl, a0, show ZBinOp.vpaddb.sse = .paddb from rfl]
      rw [byte_addb _ _ hi, h.x6 l hl i hi, byte_readW _ _ hi, Offset.add_add, Offset.add_add, negs_byte _ hj, show 1792 + 64 * m + (16 * l + i) = 1792 + (64 * m + (16 * l + i)) from Nat.add_assoc _ _ _]
      exact congrArg (· + _) (h.src _ (Nat.le_add_right _ _) hj)
    have hn : negs (chalOf σ.mem (σ.gpr .rdi)) (64 * m + (16 * l + i)) ≤ 60 := Nat.le_trans (Nat.sub_le _ _) hC.chal.len
    rw [e, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega_using [hn])
  have h12 := o1.trans o2
  refine WP.block_append_iff (M := isa) (l₁ := [Instr.zop (.vpermt2d .xmm0 .xmm8 .xmm0)]) |>.mpr (WP.mono (ord0_ok (F := fun e => negs (chalOf σ.mem (σ.gpr .rdi)) (64 * m + e))
    (fun l hl => by rw [h12.lane _ (by decide) l hl]; exact h.x8 l hl) b2) fun s3 ⟨hO, o3⟩ => ?_)
  have o := (h12.trans o3).mono (rs' := [.xmm0]) (by decide)
  have h3 : Pu σ m s3 := by
    have k3 : Keep [] s s3 := ⟨fun r _ => congrFun o.gpr r, o.rd, o.wr⟩
    have hd (r : XReg) (hr : r ∉ [XReg.xmm0]) := zOnly_zd o hr
    refine ⟨(h.keep.trans k3).mono (by decide), by rw [o.gpr]; exact h.rdi, by rw [o.gpr]; exact h.rdx, by rw [o.gpr]; exact h.r11,
      fun l hl => by rw [o.lane _ (by decide) l hl]; exact h.x6 l hl, fun e he => by rw [hd _ (by decide) e he]; exact h.x4 e he,
      fun e he => by rw [hd _ (by decide) e he]; exact h.x5 e he, fun e he => by rw [hd _ (by decide) e he]; exact h.x7 e he,
      fun l hl => by rw [o.lane _ (by decide) l hl]; exact h.x8 l hl, fun u hu l hl => ?_, by rw [o.mem]; exact h.src, by rw [o.mem]; exact h.dst, by rw [o.mem]; exact h.fr⟩
    rw [o.lane _ ((by decide : ∀ u < 4, [XReg.xmm9, .xmm10, .xmm11, .xmm12].getD u .xmm9 ∉ [XReg.xmm0]) u hu) l hl]; exact h.rows u hu l hl
  have p0 : Pw σ m 0 s3 s3 := ⟨fun _ _ _ _ => rfl, ⟨fun _ _ => rfl, rfl, rfl⟩, fun j h1 h2 => h3.src j (by omega_using [h1]) h2, h3.dst, h3.fr⟩
  refine WP.block_append_iff.mpr (WP.mono (cntPut_ok hp hm (u := 0) (by decide) rfl h3 hO p0) fun s4 p1 => ?_)
  refine WP.block_append_iff.mpr (WP.mono (cntPut_ok hp hm (u := 1) (by decide) rfl h3 hO p1) fun s5 p2 => ?_)
  refine WP.block_append_iff.mpr (WP.mono (cntPut_ok hp hm (u := 2) (by decide) rfl h3 hO p2) fun s6 p3 => ?_)
  refine WP.block_append_iff.mpr (WP.mono (cntPut_ok hp hm (u := 3) (by decide) rfl h3 hO p3) fun s7 p4 => ?_)
  refine WP.mono (ptr1_ok s7) fun s8 ⟨g, h11, hdx, h10, hz⟩ => ?_
  have k7 : ∀ r, s7.gpr r = s.gpr r := fun r => by rw [p4.keep.gpr List.not_mem_nil, o.gpr]
  have ln (r : XReg) (hr : r ≠ .xmm1) (l : Nat) (hl : l < 4) : s8.zlane r l = s3.zlane r l := by rw [g.zlane, p4.lane r hr l hl]
  have ld (r : XReg) (hr : r ≠ .xmm1) (e : Nat) (he : e < 16) : s8.zdword r e = s3.zdword r e := by rw [State.zdword, State.zdword, ln r hr _ (by omega_using [he])]
  refine ⟨⟨((h3.keep.trans p4.keep).trans g.keep).mono (by decide), ?_, ?_, ?_, fun l hl => by rw [ln _ (by decide) l hl]; exact h3.x6 l hl,
    fun e he => by rw [ld _ (by decide) e he]; exact h3.x4 e he, fun e he => by rw [ld _ (by decide) e he]; exact h3.x5 e he,
    fun e he => by rw [ld _ (by decide) e he]; exact h3.x7 e he, fun l hl => by rw [ln _ (by decide) l hl]; exact h3.x8 l hl, fun u hu l hl => ?_,
    by rw [g.mem]; exact p4.src, by rw [g.mem]; exact p4.dst, by rw [g.mem]; exact p4.fr⟩, by rw [h10, k7], by rw [hz, k7]⟩
  · rw [g.keep.gpr (by decide), k7]; exact h.rdi
  · rw [hdx, k7, h.rdx]; exact coeffAddr_add _ _ 64
  · rw [h11, k7, h.r11, Offset.add_add]; exact congrArg (fun x => _ + BitVec.ofNat 64 x) (by omega_using [])
  · rw [ln _ ((by decide : ∀ u < 4, [XReg.xmm9, .xmm10, .xmm11, .xmm12].getD u .xmm9 ≠ .xmm1) u hu) l hl]; exact h3.rows u hu l hl

theorem Pu.dv {m : Nat} {s : State} (h : Pu σ m s) {j : Nat} (hj : j < 64 * m) : Dv σ s.mem j := h.dst j hj

/-- With the counts written, before `Small.windows`. -/
structure Cd (σ s : State) : Prop where
  keep : Keep [.rax, .rcx, .rdx, .r10, .r11] σ s
  dst : ∀ j < 256, Dv σ s.mem j
  fr : Frame [⟨σ.gpr .rdx, 2048⟩] σ.mem s.mem

theorem back_ok (s : State) : WP isa (.block [.alu .sub .rdi (.imm 1024), .vop .vzeroupper]) s fun s' => Keep [.rdi] s s' ∧ s'.mem = s.mem ∧
    s'.gpr .rdi = s.gpr .rdi - BitVec.ofNat 64 1024 := by
  vrund [show BitVec.signExtend 64 (1024 : BitVec 32) = BitVec.ofNat 64 1024 from rfl]
  refine ⟨⟨fun r hr => ?_, rfl, rfl⟩, rfl, rfl⟩
  rw [List.mem_singleton] at hr
  exact (RegUpd.gpr_setReg_of_ne _ _ hr).trans rfl

theorem putsLoop_ok (hp : wnK.pre σ) {s : State} (h : Pu σ 0 s ∧ s.gpr .r10 = BitVec.ofNat 64 4) : WP isa (.loop (.block cntPuts) .ne) s (Pu σ 4) :=
  wp_countdown (cnt := .r10) (by decide) (by decide) (fun i s => Pu σ i s) (fun _ hi _ hu _ => cntPuts_ok hp hi hu) (fun _ hu => hu) h.1 h.2

theorem last_ok {s : State} (h : Pu σ 4 s) : WP isa (.block [.alu .sub .rdi (.imm 1024), .vop .vzeroupper]) s (Cd σ) :=
  WP.mono (back_ok s) fun s' ⟨k, hm, hd⟩ => ⟨⟨fun r hr => by
    by_cases e : r = .rdi
    · subst e; rw [hd, h.rdi]; exact BitVec.add_sub_cancel _ _
    · refine (h.keep.trans k).1 r ?_
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr ⊢
      simp only [hr, e, not_false_eq_true, and_self],
    k.2.1.trans h.keep.2.1, k.2.2.trans h.keep.2.2⟩, by rw [hm]; exact fun j hj => h.dst j hj, by rw [hm]; exact h.fr⟩

/-! ## Then the offsets -/

/-- The regions of `Small.windows`. -/
abbrev nar (σ s : State) : State := s.withRegions [pR (σ.gpr .rdi)] [⟨σ.gpr .rsi, 244⟩]

theorem chal_eq (hp : wnK.pre σ) {s : State} (h : Cd σ s) : ∀ i < 256, coeffAt s.mem (σ.gpr .rdi) i = coeffAt σ.mem (σ.gpr .rdi) i := fun i hi =>
  h.fr.readW (coeff_contains _ (by rw [n_eq]; exact hi)) (fun r hr => by rw [List.mem_singleton.mp hr]; exact hp.2.2.2.1) (by decide)

theorem winOffs_congr {c c' : Nat → Nat} : ∀ {n : Nat}, (∀ i < n, c i = c' i) → winOffs c n = winOffs c' n
  | 0, _ => rfl
  | n + 1, h => by rw [winOffs, winOffs, winOffs_congr fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)]

theorem offs_eq (hp : wnK.pre σ) {s : State} (h : Cd σ s) : winOffs (chalOf s.mem (σ.gpr .rdi)) 256 = winOffs (chalOf σ.mem (σ.gpr .rdi)) 256 :=
  winOffs_congr fun i hi => congrArg BitVec.toNat (chal_eq hp h i hi)

theorem nar_pre (hp : wnK.pre σ) {s : State} (h : Cd σ s) : SmallF.wdK.pre (nar σ s) := by
  have e1 : (nar σ s).gpr .rdi = σ.gpr .rdi := h.keep.gpr (by decide)
  have e2 : (nar σ s).gpr .rsi = σ.gpr .rsi := h.keep.gpr (by decide)
  have e3 : (nar σ s).gpr .rsp = σ.gpr .rsp := h.keep.gpr (by decide)
  have hC := hp.2.2.2.2.2.2.2.chal
  refine ⟨by rw [e1]; rfl, by rw [e2]; rfl, by rw [e1, e2]; exact hp.2.2.1, ?_, ?_⟩
  · have := hp.2.2.2.2.2.1
    simp only [retR, e3, e2] at this ⊢; exact this
  · rw [e1]
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [show coeffAt (nar σ s).mem (σ.gpr .rdi) i = coeffAt σ.mem (σ.gpr .rdi) i from chal_eq hp h i hi]; exact hC.co i hi
    · exact Nat.le_trans (Nat.le_of_eq (congrArg List.length (offs_eq hp (s := s) h))) hC.len

theorem nar_cov (hp : wnK.pre σ) {s : State} (h : Cd σ s) : Covers ([pR (σ.gpr .rdi)] ++ [⟨σ.gpr .rsi, 244⟩]) (s.rd ++ s.wr) ∧ Covers [⟨σ.gpr .rsi, 244⟩] s.wr := by
  rw [h.keep.2.1, h.keep.2.2, hp.1, hp.2.1]
  exact ⟨Covers.of_mem (by simp), Covers.of_mem (by simp)⟩

/-- What the code leaves. -/
def PostW (σ s' : State) : Prop := wnK.post σ s' ∧ Frame [⟨σ.gpr .rsi, 244⟩, ⟨σ.gpr .rdx, 2048⟩] σ.mem s'.mem

theorem offs_ok (hp : wnK.pre σ) {s : State} (h : Cd σ s) : WP isa Small.windows s (PostW σ) := by
  refine WP.inline SmallF.windows_correct (nar_pre hp h) (nar_cov hp h).1 (nar_cov hp h).2 fun s' _ _ _ hf _ hpost => ?_
  have e1 : (nar σ s).gpr .rdi = σ.gpr .rdi := h.keep.gpr (by decide)
  have e2 : (nar σ s).gpr .rsi = σ.gpr .rsi := h.keep.gpr (by decide)
  refine ⟨⟨fun i hi => ?_, fun j hj => ?_⟩, ?_⟩
  · have := hpost i
    simp only [e1, e2] at this
    have eo : winOffs (fun i => (coeffAt (nar σ s).mem (σ.gpr .rdi) i).toNat) 256 = winOffs (chalOf σ.mem (σ.gpr .rdi)) 256 := offs_eq hp (s := s) h
    rw [eo] at this
    exact this hi
  · have hc : ∀ i < 512, coeffAt s'.mem (σ.gpr .rdx) i = coeffAt s.mem (σ.gpr .rdx) i := fun i hi =>
      hf.readW (w := 32) (r := ⟨σ.gpr .rdx, 2048⟩) (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi]))
        (fun r hr => by rw [List.mem_singleton.mp hr]; exact hp.2.2.2.2.1.symm) (by decide)
    have := h.dst j hj
    simp only [Dv] at this
    rw [← hc j (by omega_using [hj]), ← hc (256 + j) (by omega_using [hj])] at this
    exact this
  · exact (h.fr.mono (by simp)).trans (hf.mono (by simp))

theorem windows_wp (hp : wnK.pre σ) : WP isa windows σ (PostW σ) :=
  WP.seq (WP.mono (cntInit_ok σ) fun _ h1 => WP.seq (WP.mono (cntSum_ok hp h1) fun _ h2 => WP.seq (WP.mono (cntMid_ok hp h2) fun _ h3 =>
    WP.seq (WP.mono (putsLoop_ok hp h3) fun _ h4 => WP.seq (WP.mono (last_ok h4) fun _ h5 => offs_ok hp h5)))))

/-! ## The function -/

theorem windows_correct (hk : Code.allInstrs (writesIn [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]) windows = true) (hctl : ctlOk windows = true)
    (s : State) (hs : wnK.pre s) : ∃ t s', Exec isa windows s t s' ∧ abiPreserved s s' ∧ wnK.post s s' := by
  obtain ⟨tr, s', he, ⟨hP, hf⟩, hk2⟩ := WP.keep [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] (windows_wp hs) (writesOnly_of hk)
  exact ⟨tr, s', he, abiPreserved_of_ctl hctl he (gprPreserved_of hk2 (by decide) hf (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hs.2.2.2.2.2.1
    · exact hs.2.2.2.2.2.2.1)), hP⟩

theorem windows_checks : Code.allInstrs (writesIn [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]) windows = true ∧ ctlOk windows = true := by
  decide +kernel

/-- `Small.windows` from states of which `Cd` holds. -/
theorem offs_ct : RelCT isa (Rel2 wnK.pre wnK.pub Cd) Small.windows fun _ _ => True := by
  intro x y t₁ t₂ x' y' ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ e₁ e₂
  obtain ⟨u₁, z₁, f₁, _⟩ := SmallF.windows_correct _ (nar_pre p₁ h₁)
  obtain ⟨u₂, z₂, f₂, _⟩ := SmallF.windows_correct _ (nar_pre p₂ h₂)
  have g₁ := (regionModel.inline f₁ (nar_cov p₁ h₁).1 (nar_cov p₁ h₁).2).1
  have g₂ := (regionModel.inline f₂ (nar_cov p₂ h₂).1 (nar_cov p₂ h₂).2).1
  have hu : u₁ = u₂ := by
    refine SmallF.windows_ct _ _ _ _ _ _ (nar_pre p₁ h₁) (nar_pre p₂ h₂) ?_ f₁ f₂
    have a1 : (nar σ₁ x).gpr .rdi = σ₁.gpr .rdi := h₁.keep.gpr (by decide)
    have a2 : (nar σ₂ y).gpr .rdi = σ₂.gpr .rdi := h₂.keep.gpr (by decide)
    have b1 : (nar σ₁ x).gpr .rsi = σ₁.gpr .rsi := h₁.keep.gpr (by decide)
    have b2 : (nar σ₂ y).gpr .rsi = σ₂.gpr .rsi := h₂.keep.gpr (by decide)
    refine ⟨by rw [a1, a2]; exact q.1, by rw [b1, b2]; exact q.2.1, ?_⟩
    have c {σ s : State} (p : wnK.pre σ) (h : Cd σ s) : Spec.Sha3.bytesAt s.mem (σ.gpr .rdi) 1024 = Spec.Sha3.bytesAt σ.mem (σ.gpr .rdi) 1024 :=
      List.map_congr_left fun k hk => bytes_frame (len := 1024) h.fr (fun r hr => by rw [List.mem_singleton.mp hr]; exact p.2.2.2.1) (by decide) k (List.mem_range.mp hk)
    rw [a1, a2]
    exact (congrArg Spec.MlDsa.leakBytes (c p₁ h₁)).trans (q.2.2.2.2.2.2.2.trans (congrArg Spec.MlDsa.leakBytes (c p₂ h₂)).symm)
  exact ⟨((Exec.det e₁ g₁).1.trans hu).trans (Exec.det e₂ g₂).1.symm, trivial⟩

theorem cnt_tr : (∃ hc : VG.Taint.Hint X86_64.Taint.T, (taint.check (X86_64.Taint.ofRegs [.rdx]) (.block cntInit) hc).isSome = true) ∧
    (∃ hc : VG.Taint.Hint X86_64.Taint.T, (taint.check (X86_64.Taint.ofRegs [.rdi, .r11, .r10]) (.loop (.block cntBody) .ne) hc).isSome = true) ∧
    (∃ hc : VG.Taint.Hint X86_64.Taint.T, (taint.check (X86_64.Taint.ofRegs []) (.block cntMid) hc).isSome = true) ∧
    (∃ hc : VG.Taint.Hint X86_64.Taint.T, (taint.check (X86_64.Taint.ofRegs [.rdx, .r11, .r10]) (.loop (.block cntPuts) .ne) hc).isSome = true) ∧
    ∃ hc : VG.Taint.Hint X86_64.Taint.T, (taint.check (X86_64.Taint.ofRegs []) (.block [.alu .sub .rdi (.imm 1024), .vop .vzeroupper]) hc).isSome = true :=
  ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩

theorem windows_ct : ConstantTime isa wnK.pre wnK.pub windows := by
  refine relStart (Q := fun _ _ => True) (RelCT.seq (relInv (fun σ s _ h => by rw [h]; exact cntInit_ok σ) (taintEx [.rdx] (fun x y ⟨σ₁, σ₂, _, _, q, h₁, h₂⟩ r hr => ?_) cnt_tr.1))
    (RelCT.seq (relInv (fun σ s hp h => cntSum_ok hp h) (taintEx [.rdi, .r11, .r10] (fun x y ⟨σ₁, σ₂, _, _, q, h₁, h₂⟩ r hr => ?_) cnt_tr.2.1))
    (RelCT.seq (relInv (fun σ s hp h => cntMid_ok hp h) (taintEx [] (fun _ _ _ _ h => absurd h List.not_mem_nil) cnt_tr.2.2.1))
    (RelCT.seq (relInv (fun σ s hp h => putsLoop_ok hp h) (taintEx [.rdx, .r11, .r10] (fun x y ⟨σ₁, σ₂, _, _, q, h₁, h₂⟩ r hr => ?_) cnt_tr.2.2.2.1))
    (RelCT.seq (relInv (fun σ s _ h => last_ok h) (taintEx [] (fun _ _ _ _ h => absurd h List.not_mem_nil) cnt_tr.2.2.2.2)) offs_ct)))))
  · rw [List.mem_singleton.mp hr, h₁, h₂]; exact q.2.2.1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [h₁.1.rdi, h₂.1.rdi, q.1]
    · rw [h₁.1.r11, h₂.1.r11, q.2.2.1]
    · rw [h₁.2, h₂.2]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [h₁.1.rdx, h₂.1.rdx, q.2.2.1]
    · rw [h₁.1.r11, h₂.1.r11, q.2.2.1]
    · rw [h₁.2, h₂.2]

/-- Bytes that meet the precondition. -/
def satW : State where
  gpr r := match r with | .rdi => 0x1000 | .rsi => 0x2000 | .rdx => 0x3000 | .rsp => 0x8000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := fun _ => 0
  rd := [⟨0x1000, 1024⟩]
  wr := [⟨0x2000, 244⟩, ⟨0x3000, 2048⟩]

theorem windows_verified : Verified X86_64.target windows (Half.windowsHalfContract X86_64.abi) :=
  Verified.of_correct (windows_correct windows_checks.1 windows_checks.2) windows_ct {
    pre := by sig_implies_pre [Half.windowsHalfContract, Half.windowsHalfSig, wnK, X86_64.abi, X86_64.argRegs]
    post := by sig_implies_post [Half.windowsHalfContract, Half.windowsHalfSig, wnK, X86_64.abi, X86_64.argRegs]
    pub := by sig_implies_pub [Half.windowsHalfContract, Half.windowsHalfSig, wnK, X86_64.abi, X86_64.argRegs]
    sat := by
      refine ⟨satW, ?_⟩
      sig_pre [Half.windowsHalfContract, Half.windowsHalfSig, wnK, X86_64.abi, X86_64.argRegs]
      have h0 : winOffs (chalOf (fun _ => 0) 0x1000) 256 = [] := by
        rw [show chalOf (fun _ => 0) 0x1000 = fun _ => 0 from funext fun i => by rw [chalOf, coeff0]; rfl, SmallBits.winOffs_zero]
      and_intros
      all_goals first
        | rfl
        | decide
        | exact Region.disjoint_of_sep (by decide)
        | exact ⟨⟨fun i _ => .inl (by rw [coeff0]; rfl), by exact (by rw [h0]; decide : (winOffs (chalOf (fun _ => 0) 0x1000) 256).length ≤ 60)⟩, by rw [h0]; rfl, by decide, by decide⟩ }


end VG.Proof.MlDsa.X86_64.Arith.WindowsZ
