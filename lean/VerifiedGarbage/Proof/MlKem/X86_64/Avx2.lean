module

public import VerifiedGarbage.Impl.MlKem.X86_64.Avx2
public import VerifiedGarbage.Proof.MlKem.X86_64.Avx512
import VerifiedGarbage.Proof.MlKem.X86_64.VLay42
import VerifiedGarbage.Proof.MlKem.X86_64.VPack
import VerifiedGarbage.Proof.MlKem.X86_64.VMxcsr
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.Framework.X86_64.Words
import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Impl.MlKem.X86_64.Avx2
meta import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Proof.MlKem.X86_64.EncMul
public import VerifiedGarbage.Proof.MlKem.X86_64.RowY
import VerifiedGarbage.Proof.MlKem.X86_64.VLay
import VerifiedGarbage.Proof.MlKem.PolyW
import VerifiedGarbage.Proof.MlKem.X86_64.AddSub

-- separate module: a change to the proofs of K-PKE, which import it, does not check the transforms again
/-!
# ML-KEM on x86-64: the transforms and products of K-PKE with AVX2

`ntt_ok` and `nttInv_ok`: the transforms, followed word by word as those with
AVX-512 (`Avx512.lean`, whose description of words, `Z.E`, and rules these
proofs use), a loop's iteration at a time. `terms_ok` and `sums_ok`: a row's
products of 8 pairs of coefficients, summed, and reduced once.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64.Y

open VG VG.X86_64 VG.Impl.MlKem.X86_64 VG.Impl.MlKem.X86_64.Y
open VG.Impl.MlKem.X86_64.Z (Cst ax zc r10Loop)
open VG.Spec.MlKem (Zq Poly n multiplyNTTs)
open VG.Proof.MlKem (nttL nttInvL gamma)
open VG.Proof.MlKem.X86_64.NttR (wd wd_setV256 word_split ymm_word)
open Z (E Rules Hold κ prE mtL rolL fwdR invR cstOk zc_lt Near)

/-- The words of a register, or of 32 bytes of memory. -/
abbrev Ws := List E

/-! ## The instructions, word by word -/

/-- `s'` is `s` with the words of `d` set to `v 0` to `v 15`. -/
structure WUpd (s s' : State) (d : XReg) (v : Nat → BitVec 16) : Prop where
  val : ∀ e < 16, wd s' d e = v e
  other : ∀ r, r ≠ d → ∀ e < 16, wd s' r e = wd s r e
  gpr : s'.gpr = s.gpr
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  syms : s'.syms = s.syms

theorem mod8_lt (e : Nat) : e % 8 < 8 := Nat.mod_lt _ (by decide)

theorem WUpd.setV (s : State) (d : XReg) (f : Nat → BitVec 128) :
    WUpd s (s.setV .l256 d (f 0) (f 1)) d (fun e => word (f (e / 8)) (e % 8)) :=
  ⟨fun e he => by
      rw [wd_setV256, ifp rfl]
      rcases (by omega_using [he] : e / 8 = 0 ∨ e / 8 = 1) with h | h <;> rw [h] <;> rfl,
    fun r hr e _ => by rw [wd_setV256, ifn hr], rfl, rfl, rfl, rfl, rfl⟩

theorem WUpd.congr {s s' : State} {d : XReg} {v w : Nat → BitVec 16} (h : WUpd s s' d v) (hv : ∀ e < 16, v e = w e) :
    WUpd s s' d w := { h with val := fun e he => (h.val e he).trans (hv e he) }

theorem wp_vop {is : List Instr} {s : State} {Q : State → Prop} {o : VOp} {d : XReg} {v : Nat → BitVec 16}
    (h : WUpd s (o.exec s) d v) (k : ∀ s', WUpd s s' d v → WP isa (.block is) s' Q) : WP isa (.block (.vop o :: is)) s Q :=
  WP.block_cons_iff.mpr ⟨_, by simp only [exec], k _ h⟩

theorem upd_bin {f : BitVec 16 → BitVec 16 → BitVec 16} (op : VBinOp)
    (hf : ∀ a b, ∀ i < 8, word (op.sse.eval a b) i = f (word a i) (word b i)) (s : State) (d a b : XReg) :
    WUpd s ((VOp.vbin op .l256 d a b).exec s) d fun e => f (wd s a e) (wd s b e) :=
  (WUpd.setV s d fun l => op.sse.eval (s.lane a l) (s.lane b l)).congr fun e _ => hf _ _ _ (mod8_lt e)

theorem upd_addw (s : State) (d a b : XReg) : WUpd s ((VOp.vbin .vpaddw .l256 d a b).exec s) d fun e => wd s a e + wd s b e :=
  upd_bin .vpaddw (fun _ _ _ hi => word_paddw _ _ hi) s d a b

theorem upd_subw (s : State) (d a b : XReg) : WUpd s ((VOp.vbin .vpsubw .l256 d a b).exec s) d fun e => wd s a e - wd s b e :=
  upd_bin .vpsubw (fun _ _ _ hi => word_psubw _ _ hi) s d a b

theorem upd_mullw (s : State) (d a b : XReg) : WUpd s ((VOp.vbin .vpmullw .l256 d a b).exec s) d fun e =>
    (mulWordsSigned (wd s a e) (wd s b e)).extractLsb' 0 16 :=
  upd_bin .vpmullw (f := fun x y => (mulWordsSigned x y).extractLsb' 0 16) (fun _ _ _ hi => word_pmullw _ _ hi) s d a b

theorem upd_mulhw (s : State) (d a b : XReg) : WUpd s ((VOp.vbin .vpmulhw .l256 d a b).exec s) d fun e =>
    (mulWordsSigned (wd s a e) (wd s b e)).extractLsb' 16 16 :=
  upd_bin .vpmulhw (f := fun x y => (mulWordsSigned x y).extractLsb' 16 16) (fun _ _ _ hi => word_pmulhw _ _ hi) s d a b

theorem upd_and (s : State) (d a b : XReg) : WUpd s ((VOp.vbin .vpand .l256 d a b).exec s) d fun e => wd s a e &&& wd s b e :=
  upd_bin .vpand (f := (· &&& ·)) (fun a b _ _ => word_pand a b) s d a b

theorem upd_mov (s : State) (d a : XReg) : WUpd s ((VOp.vmovdqa .l256 d a).exec s) d fun e => wd s a e :=
  WUpd.setV s d fun l => s.lane a l

theorem upd_sra (s : State) (d a : XReg) (n : BitVec 8) :
    WUpd s ((VOp.vshift .psraw .l256 d a n).exec s) d fun e => (wd s a e).sshiftRight (min n.toNat 16) :=
  (WUpd.setV s d fun l => XShiftOp.psraw.eval (s.lane a l) n).congr fun e _ => word_psraw _ _ (mod8_lt e)

theorem upd_blendw (s : State) (d a b : XReg) (n : BitVec 8) :
    WUpd s ((VOp.vpblendw .l256 d a b n).exec s) d fun e => if n.getLsbD (e % 8) then wd s b e else wd s a e :=
  (WUpd.setV s d fun l => blendWords (s.lane a l) (s.lane b l) n).congr fun e _ => by
    rw [blendWords, word_ofWords _ (mod8_lt e)]; rfl

/-- Where word `e` of the result of an exchange comes from: the word of the first operand, that and 16 of
the second, or 32: zero. -/
def ix (e : Nat) : Sh → Nat
  | .lo128 => if e < 8 then e else e + 8
  | .hi128 => if e < 8 then e + 8 else e + 16
  | .loQ => if e % 8 < 4 then e else e + 12
  | .hiQ => if e % 8 < 4 then e + 4 else e + 16
  | .loD => (if e / 2 % 2 = 0 then 0 else 16) + (8 * (e / 8) + (2 * (e % 8 / 4) + e % 2))
  | .hiD => (if e / 2 % 2 = 0 then 0 else 16) + (8 * (e / 8) + (4 + 2 * (e % 8 / 4) + e % 2))
  | .up => if e % 4 < 2 then 32 else e - 2
  | .down => if e % 4 < 2 then e + 2 else 32
  | .mix => if e / 2 % 2 = 0 then e else e + 16

/-- Word `k` of two registers. -/
def wd2 (s : State) (a b : XReg) (k : Nat) : BitVec 16 := if k < 16 then wd s a k else if k < 32 then wd s b (k - 16) else 0

theorem wd_lane (s : State) (r : XReg) {l i : Nat} (hi : i < 8) : word (s.lane r l) i = wd s r (8 * l + i) := by
  rw [wd, show (8 * l + i) / 8 = l by omega_using [hi], show (8 * l + i) % 8 = i by omega_using [hi]]

/-- A word of the first operand, or of the second. -/
theorem wd2_a {s : State} {a b : XReg} {k : Nat} (h : k < 16) : wd2 s a b k = wd s a k := by rw [wd2, ifp h]
theorem wd2_b {s : State} {a b : XReg} {k : Nat} (h : k < 16) : wd2 s a b (16 + k) = wd s b k := by
  rw [wd2, ifn (by omega_using []), ifp (by omega_using [h]), Nat.add_sub_cancel_left]

/-- What the instruction of an exchange does. -/
def Sh.op (d a b : XReg) : Sh → VOp
  | .lo128 => .vperm2i128 d a b 0x20
  | .hi128 => .vperm2i128 d a b 0x31
  | .loQ => .vbin .vpunpcklqdq .l256 d a b
  | .hiQ => .vbin .vpunpckhqdq .l256 d a b
  | .loD => .vbin .vpunpckldq .l256 d a b
  | .hiD => .vbin .vpunpckhdq .l256 d a b
  | .up => .vshift .psllq .l256 d a 32
  | .down => .vshift .psrlq .l256 d a 32
  | .mix => .vpblendd .l256 d a b 0xAA

theorem Sh.code_eq (d a b : XReg) (x : Sh) : x.code d a b = .vop (Sh.op d a b x) := by cases x <;> rfl

theorem upd_sh (x : Sh) (s : State) (d a b : XReg) :
    WUpd s ((Sh.op d a b x).exec s) d fun e => wd2 s a b (ix e x) := by
  have bin : ∀ op : VBinOp, WUpd s ((VOp.vbin op .l256 d a b).exec s) d fun e => word (op.sse.eval (s.lane a (e / 8)) (s.lane b (e / 8))) (e % 8) :=
    fun op => WUpd.setV s d fun l => op.sse.eval (s.lane a l) (s.lane b l)
  cases x <;> simp only [Sh.op, ix]
  · refine (WUpd.setV s d (perm2Lanes (s.lane a) (s.lane b) 0x20)).congr fun e he => ?_
    rcases (by omega_using [he] : e / 8 = 0 ∨ e / 8 = 1) with h | h
    · rw [h, ifp (by omega_using [h]), wd2_a he, wd, h]; rfl
    · rw [h, ifn (by omega_using [h]), show e + 8 = 16 + (8 * 0 + e % 8) by omega_using [h, he], wd2_b (by omega_using []), ← wd_lane _ _ (mod8_lt e)]; rfl
  · refine (WUpd.setV s d (perm2Lanes (s.lane a) (s.lane b) 0x31)).congr fun e he => ?_
    rcases (by omega_using [he] : e / 8 = 0 ∨ e / 8 = 1) with h | h
    · rw [h, ifp (by omega_using [h]), show e + 8 = 8 * 1 + e % 8 by omega_using [h, he], wd2_a (by omega_using []), ← wd_lane _ _ (mod8_lt e)]; rfl
    · rw [h, ifn (by omega_using [h]), show e + 16 = 16 + (8 * 1 + e % 8) by omega_using [h, he], wd2_b (by omega_using []), ← wd_lane _ _ (mod8_lt e)]; rfl
  · refine (bin .vpunpcklqdq).congr fun e he => ?_
    simp only [VBinOp.sse, word_punpcklqdq _ _ (mod8_lt e)]
    split
    · rw [wd2_a he]; rfl
    · rw [show e + 12 = 16 + (8 * (e / 8) + (e % 8 - 4)) by omega_using [‹¬ e % 8 < 4›], wd2_b (by omega_using [he]), ← wd_lane _ _ (by omega_using [])]
  · refine (bin .vpunpckhqdq).congr fun e he => ?_
    simp only [VBinOp.sse, word_punpckhqdq _ _ (mod8_lt e)]
    split
    · rw [show e + 4 = 8 * (e / 8) + (4 + e % 8) by omega_using [], wd2_a (by omega_using [he, ‹e % 8 < 4›]), ← wd_lane _ _ (by omega_using [‹e % 8 < 4›])]
    · rw [show e + 16 = 16 + e by omega_using [], wd2_b he]; rfl
  · refine (bin .vpunpckldq).congr fun e he => ?_
    simp only [VBinOp.sse, word_punpckldq _ _ (mod8_lt e), show e % 8 / 2 % 2 = e / 2 % 2 by omega_using [], show e % 8 % 2 = e % 2 by omega_using []]
    split
    · rw [Nat.zero_add, wd2_a (by omega_using [he]), wd_lane _ _ (by omega_using [])]
    · rw [wd2_b (by omega_using [he]), wd_lane _ _ (by omega_using [])]
  · refine (bin .vpunpckhdq).congr fun e he => ?_
    simp only [VBinOp.sse, word_punpckhdq _ _ (mod8_lt e), show e % 8 / 2 % 2 = e / 2 % 2 by omega_using [], show e % 8 % 2 = e % 2 by omega_using []]
    split
    · rw [Nat.zero_add, wd2_a (by omega_using [he]), wd_lane _ _ (by omega_using [])]
    · rw [wd2_b (by omega_using [he]), wd_lane _ _ (by omega_using [])]
  · refine (WUpd.setV s d fun l => XShiftOp.psllq.eval (s.lane a l) 32).congr fun e he => ?_
    simp only [NttR.word_psllq32 _ (mod8_lt e), show e % 8 % 4 = e % 4 by omega_using []]
    split
    · rfl
    · rw [show e - 2 = 8 * (e / 8) + (e % 8 - 2) by omega_using [‹¬ e % 4 < 2›], wd2_a (by omega_using [he]), wd_lane _ _ (by omega_using [])]
  · refine (WUpd.setV s d fun l => XShiftOp.psrlq.eval (s.lane a l) 32).congr fun e he => ?_
    simp only [NttR.word_psrlq32 _ (mod8_lt e), show e % 8 % 4 = e % 4 by omega_using []]
    split
    · rw [show e + 2 = 8 * (e / 8) + (e % 8 + 2) by omega_using [], wd2_a (by omega_using [he, ‹e % 4 < 2›]), wd_lane _ _ (by omega_using [‹e % 4 < 2›])]
    · rfl
  · refine (WUpd.setV s d fun l => blendDwords (s.lane a l) (s.lane b l) ((0xAA : BitVec 8).extractLsb' (4 * l) 4)).congr fun e he => ?_
    rw [NttR.word_blend _ _ _ (mod8_lt e)]
    have h : ((0xAA : BitVec 8).extractLsb' (4 * (e / 8)) 4).getLsbD (e % 8 / 2) = !decide (e / 2 % 2 = 0) := by
      revert e; decide
    rw [h]
    by_cases h' : e / 2 % 2 = 0
    · rw [ifp h', wd2_a he, decide_eq_true h']; rfl
    · rw [ifn h', show e + 16 = 16 + e by omega_using [], wd2_b he, decide_eq_false h']; rfl

/-- What a block leaves of the state: the words of registers other than `ds`, and all but the registers. -/
structure Same (ds : List XReg) (s s' : State) : Prop where
  other : ∀ r, r ∉ ds → ∀ e < 16, wd s' r e = wd s r e
  gpr : s'.gpr = s.gpr
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  syms : s'.syms = s.syms

theorem Same.refl (ds : List XReg) (s : State) : Same ds s s := ⟨fun _ _ _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem WUpd.same {s s' : State} {d : XReg} {v : Nat → BitVec 16} (h : WUpd s s' d v) : Same [d] s s' :=
  ⟨fun r hr => h.other r (by simpa using hr), h.gpr, h.mem, h.rd, h.wr, h.syms⟩

theorem Same.trans {ds ds' : List XReg} {s s' s'' : State} (h : Same ds s s') (h' : Same ds' s' s'') : Same (ds ++ ds') s s'' :=
  ⟨fun r hr e he => by
      rw [List.mem_append, not_or] at hr; rw [h'.other r hr.2 e he, h.other r hr.1 e he],
    h'.gpr.trans h.gpr, h'.mem.trans h.mem, h'.rd.trans h.rd, h'.wr.trans h.wr, h'.syms.trans h.syms⟩

theorem Same.mono {ds ds' : List XReg} {s s' : State} (h : Same ds s s') (hs : ∀ r ∈ ds, r ∈ ds') : Same ds' s s' :=
  { h with other := fun r hr => h.other r fun h => hr (hs r h) }

/-! ### Permutations by a register -/

theorem byte_ofBytes (f : Nat → BitVec 8) {i : Nat} (hi : i < 16) : byte (ofBytes f) i = f i := by
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  simp only [byte, BitVec.getLsbD_extractLsb', decide_eq_true hr, Bool.true_and]
  exact getLsbD_ofBytes f hi hr

theorem word_bytes (x : BitVec 128) (i : Nat) : word x i = byte x (2 * i + 1) ++ byte x (2 * i) := by
  apply BitVec.eq_of_getLsbD_eq; intro m hm
  rw [getLsbD_word, decide_eq_true hm, Bool.true_and, BitVec.getLsbD_append]
  by_cases a : m < 8
  · rw [ifp a, byte, BitVec.getLsbD_extractLsb', decide_eq_true a, Bool.true_and]; congr 1; omega_using []
  · rw [ifn a, byte, BitVec.getLsbD_extractLsb', decide_eq_true (show m - 8 < 8 by omega_using [hm]), Bool.true_and]
    congr 1; omega_using [a]

theorem byte_word (x : BitVec 128) (i : Nat) :
    byte x (2 * i) = (word x i).extractLsb' 0 8 ∧ byte x (2 * i + 1) = (word x i).extractLsb' 8 8 := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro m hm <;>
    simp only [byte, word, BitVec.getLsbD_extractLsb', hm, decide_true, Bool.true_and,
      show 0 + m < 16 by omega_using [hm], show 8 + m < 16 by omega_using [hm]] <;> congr 1 <;> omega_using []

/-- Word `w` of `vpshufb`, whose bytes are the two of word `j`. -/
theorem shufb_word {a m : BitVec 128} {w j : Nat} (hw : w < 8) (hj : j < 8) (h : word m w = BitVec.ofNat 16 (2 * j + 256 * (2 * j + 1))) :
    word (XBinOp.eval .pshufb a m) w = word a j := by
  have hb := byte_word m w
  rw [h] at hb
  rw [word_bytes, word_bytes a j, show XBinOp.eval .pshufb a m = ofBytes (fun i => if (byte m i).msb then 0 else byte a ((byte m i).extractLsb' 0 4).toNat) from rfl,
    byte_ofBytes _ (by omega_using [hw]), byte_ofBytes _ (by omega_using [hw])]
  simp only [hb.1, hb.2]
  have : ∀ j < 8, ((BitVec.ofNat 16 (2 * j + 256 * (2 * j + 1))).extractLsb' 0 8).msb = false ∧
      ((BitVec.ofNat 16 (2 * j + 256 * (2 * j + 1))).extractLsb' 8 8).msb = false ∧
      (((BitVec.ofNat 16 (2 * j + 256 * (2 * j + 1))).extractLsb' 0 8).extractLsb' 0 4).toNat = 2 * j ∧
      (((BitVec.ofNat 16 (2 * j + 256 * (2 * j + 1))).extractLsb' 8 8).extractLsb' 0 4).toNat = 2 * j + 1 := by decide
  obtain ⟨h1, h2, h3, h4⟩ := this j hj
  simp only [h1, h2, h3, h4, Bool.false_eq_true, ite_false]

theorem upd_swap (s : State) (d a i : XReg)
    (hi : ∀ e < 16, wd s i e = BitVec.ofNat 16 (2 * (e % 8 ^^^ 1) + 256 * (2 * (e % 8 ^^^ 1) + 1))) :
    WUpd s ((VOp.vbin .vpshufb .l256 d a i).exec s) d fun e => wd s a (e + 1 - 2 * (e % 2)) :=
  (WUpd.setV s d fun l => XBinOp.eval .pshufb (s.lane a l) (s.lane i l)).congr fun e he => by
    have hx : e % 8 ^^^ 1 < 8 ∧ 8 * (e / 8) + (e % 8 ^^^ 1) = e + 1 - 2 * (e % 2) := by
      revert e; decide
    rw [shufb_word (mod8_lt e) hx.1 (hi e he), wd_lane _ _ hx.1, hx.2]

theorem dword_words (s : State) (r : XReg) {j : Nat} (hj : j < 8) :
    ((s.ymm r).extractLsb' (32 * j) 32).toNat = (wd s r (2 * j)).toNat + 65536 * (wd s r (2 * j + 1)).toNat := by
  rw [← ymm_word s r (by omega_using [hj]), ← ymm_word s r (by omega_using [hj])]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, show 16 * (2 * j) = 32 * j by omega_using [],
    show 16 * (2 * j + 1) = 32 * j + 16 by omega_using [], Nat.pow_add, ← Nat.div_div_eq_div_mul]
  omega_using []

theorem bit_d256 (f : Nat → BitVec 32) {i : Nat} (hi : i < 256) :
    (f 7 ++ f 6 ++ f 5 ++ f 4 ++ f 3 ++ f 2 ++ f 1 ++ f 0).getLsbD i = (f (i / 32)).getLsbD (i % 32) := by
  obtain ⟨j, t, hj, ht, rfl⟩ : ∃ j t, j < 8 ∧ t < 32 ∧ i = 32 * j + t :=
    ⟨i / 32, i % 32, by omega_using [hi], by omega_using [], by omega_using []⟩
  rw [show (32 * j + t) / 32 = j by omega_using [ht], show (32 * j + t) % 32 = t by omega_using [ht]]
  have low : ∀ {w : Nat} (x : BitVec w) (y : BitVec 32), (x ++ y).getLsbD (32 * 0 + t) = y.getLsbD t := fun x y => by
    rw [BitVec.getLsbD_append, ite_eq_left (by omega_using [ht]), Nat.mul_zero, Nat.zero_add]
  have up : ∀ {w : Nat} (x : BitVec w) (y : BitVec 32) (j : Nat), (x ++ y).getLsbD (32 * (j + 1) + t) = x.getLsbD (32 * j + t) :=
    fun x y j => by
      rw [BitVec.getLsbD_append, ite_eq_right (by omega_using []), show 32 * (j + 1) + t - 32 = 32 * j + t by omega_using []]
  match j, hj with
  | 0, _ => exact low _ _
  | 1, _ => exact (up _ _ 0).trans (low _ _)
  | 2, _ => exact (up _ _ 1).trans ((up _ _ 0).trans (low _ _))
  | 3, _ => rw [up _ _ 2, up _ _ 1, up _ _ 0, low]
  | 4, _ => rw [up _ _ 3, up _ _ 2, up _ _ 1, up _ _ 0, low]
  | 5, _ => rw [up _ _ 4, up _ _ 3, up _ _ 2, up _ _ 1, up _ _ 0, low]
  | 6, _ => rw [up _ _ 5, up _ _ 4, up _ _ 3, up _ _ 2, up _ _ 1, up _ _ 0, low]
  | 7, _ => rw [up _ _ 6, up _ _ 5, up _ _ 4, up _ _ 3, up _ _ 2, up _ _ 1, up _ _ 0, Nat.mul_zero, Nat.zero_add]

theorem upd_permd {f : Nat → Nat} (s : State) (d i a : XReg) (hf : ∀ j < 8, f j < 8 ∧ wd s i (2 * j) = BitVec.ofNat 16 (f j)) :
    WUpd s ((VOp.vpermd d i a).exec s) d fun e => wd s a (2 * f (e / 2) + e % 2) := by
  refine (WUpd.setV s d fun l => (permDwords (s.ymm i) (s.ymm a)).extractLsb' (128 * l) 128).congr fun e he => ?_
  have hq : ∀ j < 8, ((s.ymm i).extractLsb' (32 * j) 3).toNat = f j := fun j hj => by
    have h := dword_words s i hj
    rw [(hf j hj).2] at h
    have hj' := (hf j hj).1
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat] at h ⊢
    omega_using [h, hj']
  have key : ∀ j < 8, ∀ t < 32, (permDwords (s.ymm i) (s.ymm a)).getLsbD (32 * j + t) = (s.ymm a).getLsbD (32 * f j + t) := fun j hj t ht => by
    refine (bit_d256 (fun k => (s.ymm a).extractLsb' (32 * ((s.ymm i).extractLsb' (32 * k) 3).toNat) 32)
      (by omega_using [hj, ht])).trans ?_
    rw [show (32 * j + t) / 32 = j by omega_using [ht], show (32 * j + t) % 32 = t by omega_using [ht], hq j hj,
      BitVec.getLsbD_extractLsb', decide_eq_true ht, Bool.true_and]
  rw [← ymm_word s a (by have := (hf (e / 2) (by omega_using [he])).1; omega_using [this])]
  apply BitVec.eq_of_getLsbD_eq; intro t ht
  simp only [word, BitVec.getLsbD_extractLsb', ht, decide_true, Bool.true_and, decide_eq_true (show 16 * (e % 8) + t < 128 by omega_using [ht])]
  rw [show 128 * (e / 8) + (16 * (e % 8) + t) = 32 * (e / 2) + (16 * (e % 2) + t) by omega_using [], key _ (by omega_using [he]) _ (by omega_using [ht])]
  exact congrArg _ (by omega_using [])

theorem mt_ok {b t z zn : XReg} {s : State} (hb : b ≠ t) (hb15 : b ≠ .xmm15) (hz : z ≠ t) (ht : t ≠ .xmm15)
    (hq : ∀ e < 16, wd s .xmm15 e = 3329#16) :
    WP isa (.block (Y.mt b t z zn)) s fun s' => Same [b, t] s s' ∧
      ∀ e < 16, wd s zn e = wd s z e * 62209#16 → wd s' b e = W.montW (wd s b e) (wd s z e) := by
  refine wp_vop (upd_mullw s t b zn) fun s1 u1 => wp_vop (upd_mulhw s1 b b z) fun s2 u2 =>
    wp_vop (upd_mulhw s2 t t .xmm15) fun s3 u3 => wp_vop (upd_subw s3 b b t) fun s4 u4 => WP.block_nil
      ⟨((u1.same.trans u2.same).trans (u3.same.trans u4.same)).mono (by simp), fun e he h => ?_⟩
  rw [u4.val e he, u3.val e he, u3.other b hb e he, u2.val e he, u2.other t hb.symm e he, u1.val e he, u1.other b hb e he,
    u1.other z hz e he, u2.other _ hb15.symm e he, u1.other _ ht.symm e he, hq e he, h, W.montW]
  simp only [NttR.lo_mul, BitVec.mul_assoc]
  rfl

/-- `q` added to the words of `x` below 0. -/
theorem cadd_ok {x t : XReg} {s : State} (hx : x ≠ t) (ht : t ≠ .xmm15) (hq : ∀ e < 16, wd s .xmm15 e = 3329#16) :
    WP isa (.block ([Y.ysh .psraw t x 15, Y.yb .vpand t t .xmm15, Y.yb .vpaddw x x t] : List Instr)) s fun s' => Same [x, t] s s' ∧
      ∀ e < 16, wd s' x e = W.caddW (wd s x e) := by
  refine wp_vop (upd_sra s t x 15) fun s1 u1 => wp_vop (upd_and s1 t t .xmm15) fun s2 u2 =>
    wp_vop (upd_addw s2 x x t) fun s3 u3 => WP.block_nil
      ⟨((u1.same.trans u2.same).trans u3.same).mono (by simp), fun e he => ?_⟩
  rw [u3.val e he, u2.val e he, u2.other x hx e he, u1.val e he, u1.other x hx e he, u1.other _ ht.symm e he, hq e he]
  rfl

/-! ## The table -/

theorem rows_length : rows.length = 254 := by decide +kernel

theorem rows_all : rows.all (·.all cstOk) = true := by decide +kernel

/-- The constants are words. -/
theorem rows_ok (k e : Nat) : ((rows.getD k []).getD e default).val < 65536 := by
  refine Z.val_lt ?_
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rcases h : rows[k]? with _ | r
  · rfl
  · rcases h' : r[e]? with _ | c
    · simp only [Option.getD_some, h']; rfl
    · simp only [Option.getD_some, h']
      exact List.all_eq_true.mp (List.all_eq_true.mp rows_all r (List.mem_of_getElem? h)) c (List.mem_of_getElem? h')

theorem yTab_length : yTab.length = 1016 := by
  rw [yTab, Z.length_flatMap (m := 4) fun _ => by simp, rows_length]

theorem yTab_get {k i : Nat} (hk : k < 254) (hi : i < 4) {j : Nat} (hj : j < 4) :
    (yTab.getD (4 * k + i) 0).extractLsb' (16 * j) 16 = BitVec.ofNat 16 ((rows.getD k []).getD (4 * i + j) default).val := by
  rw [yTab, Z.getD_flatMap (m := 4) (fun _ => by simp) [] 0 rows k i (by rw [rows_length]; exact hk) hi]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
  simp only [← List.getD_eq_getElem?_getD]
  have h0 := rows_ok k (4 * i); have h1 := rows_ok k (4 * i + 1)
  have h2 := rows_ok k (4 * i + 2); have h3 := rows_ok k (4 * i + 3)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rcases (by omega_using [hj] : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  all_goals
    simp only [Nat.reduceMul, Nat.reducePow, Nat.add_zero]
    omega_using [h0, h1, h2, h3]

/-- A word of the table. -/
abbrev rowW (k e : Nat) : BitVec 16 := BitVec.ofNat 16 ((rows.getD k []).getD e default).val

theorem tbl_ok {s : State} {d : XReg} {m : MemOp} {k : Nat} (hk : k < 254) (hb : s.gpr m.base = s.syms yTbl)
    (ha : s.ea m = s.gpr m.base + BitVec.ofNat 64 (32 * k)) :
    WP isa (.block [.vmovdquTbl d m yTbl yTab]) s fun s' => WUpd s s' d (rowW k) := by
  have hn : (s.ea m - s.gpr m.base).toNat = 32 * k := by
    rw [ha, Offset.add_sub_cancel_left, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega_using [hk])
  refine WP.block_cons_iff.mpr ⟨_, by
    simp only [exec, hn]
    rw [ifp ⟨hb, by omega_using [], by rw [yTab_length]; omega_using [hk]⟩], WP.block_nil ?_⟩
  refine (WUpd.setV s d fun l => yTab.getD (32 * k / 8 + (2 * l + 1)) 0 ++ yTab.getD (32 * k / 8 + 2 * l) 0).congr
    fun e he => ?_
  rw [NttR.word_cat _ _ (mod8_lt e), show 32 * k / 8 = 4 * k by omega_using []]
  split
  · rename_i h
    rw [yTab_get hk (by omega_using [he]) (by omega_using []), show 4 * (2 * (e / 8)) + e % 8 % 4 = e by omega_using [h]]
  · rename_i h
    rw [yTab_get hk (by omega_using [he]) (by omega_using []), show 4 * (2 * (e / 8) + 1) + e % 8 % 4 = e by omega_using [h]]

theorem yrow_ok {s : State} {d : XReg} {k : Nat} (hk : k < 254) (hb : s.gpr .r9 = s.syms yTbl) :
    WP isa (.block [yrow d k]) s fun s' => WUpd s s' d (rowW k) :=
  tbl_ok hk hb (ea_at s .r9 (32 * k))

/-- The registers hold rows of the table. -/
def Consts (l : List (XReg × Nat)) (s : State) : Prop := ∀ p ∈ l, ∀ e < 16, wd s p.1 e = rowW p.2 e

theorem Consts.same {l : List (XReg × Nat)} {ds : List XReg} {s s' : State} (h : Consts l s) (u : Same ds s s')
    (hd : ∀ p ∈ l, p.1 ∉ ds) : Consts l s' := fun p hp e he => (u.other _ (hd p hp) e he).trans (h p hp e he)

theorem rows_set : ∀ (l : List (XReg × Nat)) {s : State}, (l.map (·.1)).Nodup → (∀ p ∈ l, p.2 < 254) → s.gpr .r9 = s.syms yTbl →
    WP isa (.block (l.map fun p => yrow p.1 p.2)) s fun s' => Same (l.map (·.1)) s s' ∧ Consts l s'
  | [], s, _, _, _ => WP.block_nil ⟨⟨fun _ _ _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ h => absurd h List.not_mem_nil⟩
  | p :: l, s, hn, hk, h9 => by
    rw [List.map_cons, List.nodup_cons] at hn
    refine (WP.block_append_iff (M := isa) (l₁ := ([yrow p.1 p.2] : List Instr))).mpr
      (WP.mono (yrow_ok (hk p List.mem_cons_self) h9) fun s1 u1 => WP.mono (rows_set l hn.2 (fun p h => hk p (List.mem_cons_of_mem _ h))
        (by rw [u1.gpr, u1.syms]; exact h9)) fun s2 ⟨u2, v2⟩ => ⟨u1.same.trans u2, fun p' h' e he => ?_⟩)
    rcases List.mem_cons.mp h' with rfl | h'
    · rw [u2.other _ hn.1 e he, u1.val e he]
    · exact v2 p' h' e he

/-! ## Memory -/

theorem yld_ok {s : State} {d : XReg} {m : MemOp} (h : InRegions (s.rd ++ s.wr) (s.ea m) 32) :
    WP isa (.block [yld d m]) s fun s' => WUpd s s' d fun e => wordAt s.mem (s.ea m) e := by
  refine WP.block_cons_iff.mpr ⟨_, by
    simp only [yld, exec, State.load256]
    rw [ifp h]; rfl, WP.block_nil ?_⟩
  refine (WUpd.setV s d fun l => (s.mem.readW (s.ea m) 256).extractLsb' (128 * l) 128).congr fun e he => ?_
  have := readW_extract (k := 2 * e) (n := 2) s.mem (s.ea m) (w := 256) (by omega_using [he])
  rw [show 8 * (2 * e) = 16 * e by omega_using []] at this
  rw [wordAt, wAddr, ← this, ← word_split _ he]
  rcases (by omega_using [he] : e / 8 = 0 ∨ e / 8 = 1) with h | h <;> rw [h] <;> rfl

theorem yst_ok {s : State} {r : XReg} {m : MemOp} (h : InRegions s.wr (s.ea m) 32) :
    WP isa (.block [yst m r]) s fun s' => s' = { s with mem := s.mem.writeW (s.ea m) (s.ymm r) } :=
  WP.block_cons_iff.mpr ⟨_, by
    simp only [yst, exec, State.store256]
    rw [ifp h], WP.block_nil rfl⟩

/-- The words that `yst` stores. -/
theorem wordAt_yst (m : Mem) (p : Addr) (s : State) (r : XReg) {e : Nat} (he : e < 16) :
    wordAt (m.writeW p (s.ymm r)) p e = wd s r e := by
  have := readW_writeW_inside m p (s.ymm r) (k := 2 * e) (n := 2) (by omega_using [he]) (by decide)
  rw [show 8 * (2 * e) = 16 * e by omega_using []] at this
  rw [wordAt, wAddr, this, ← ymm_word s r he]

/-- Words out of the way of a change to the memory. -/
theorem word_keep {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {p : Addr} (hd : ∀ r ∈ rs, (⟨p, 32⟩ : Region).Disjoint r)
    {e : Nat} (he : e < 16) : wordAt m' p e = wordAt m p e :=
  hf.readW (r := ⟨p, 32⟩) (w := 16) (Offset.contains_base p (by omega_using [he]) (by omega_using [he])) hd (by decide)

/-! ## Following the words -/

/-- The words of `l` are the constants `ks`. -/
def isW : List Nat → Ws → Bool
  | [], _ => true
  | k :: ks, .c (.w v) :: l => Nat.beq v k && isW ks l
  | _, _ => false

/-- The words of rows 1 and 2 of the table. -/
def swapW : List Nat := (List.range 16).map fun e => 2 * (e % 8 ^^^ 1) + 256 * (2 * (e % 8 ^^^ 1) + 1)
def permW : List Nat := (List.range 16).map fun e => if e % 2 = 0 then 2 * (e / 2 % 4) + e / 2 / 4 else 0

def shL (x : Sh) (a b : Ws) : Ws := (List.range 16).map fun e =>
  let k := ix e x
  bif Nat.blt k 16 then Z.Y.get a k else bif Nat.blt k 32 then Z.Y.get b (k - 16) else .junk

def permL (a : Ws) : Ws := (List.range 16).map fun e => Z.Y.get a (2 * (2 * (e / 2 % 4) + e / 2 / 4) + e % 2)

/-- The registers of a step are ones the machine follows. -/
def Op.ok : Op → Bool
  | .row d _ | .rowH d _ | .mov d _ | .sh _ d _ _ | .bytes d _ _ | .dwords d _ _ | .add d _ _ | .sub d _ _ => d != .xmm15
  | .mt b t z _ => b != t && b != .xmm15 && z != t && t != .xmm15
  | .st _ _ => true

/-- A step, with `rax` at row `w`. -/
def step (R : Rules) (w : Nat) (σ : Z.St) : Op → Option Z.St
  | .row d k => bif Nat.blt k 254 then some (σ.set d ((rows.getD k []).map .c)) else none
  | .rowH d k => bif Nat.blt (k + w) 254 then some (σ.set d ((rows.getD (k + w) []).map .c)) else none
  | .mov d a => some (σ.set d (σ.reg a))
  | .sh x d a b => some (σ.set d (shL x (σ.reg a) (σ.reg b)))
  | .bytes d a i => bif isW swapW (σ.reg i) then some (σ.set d (rolL (σ.reg a))) else none
  | .dwords d i a => bif isW permW (σ.reg i) then some (σ.set d (permL (σ.reg a))) else none
  | .add d a b => some (σ.set d ((σ.reg a).zipWith R.add (σ.reg b)))
  | .sub d a b => some (σ.set d ((σ.reg a).zipWith R.sub (σ.reg b)))
  | .mt b t z zn => some ((σ.set t []).set b (mtL R (σ.reg b) (σ.reg z) (σ.reg zn)))
  | .st k r => bif Nat.blt k σ.mem.length then some { σ with mem := σ.mem.set k (σ.reg r) } else none

def steps (R : Rules) (w : Nat) (σ : Z.St) : List Op → Option Z.St
  | [] => some σ
  | i :: is => (step R w σ i).bind fun σ' => steps R w σ' is

theorem isW_get : ∀ {ks : List Nat} {l : Ws}, isW ks l = true → ∀ e < ks.length, Z.Y.get l e = .c (.w (ks.getD e 0))
  | k :: ks, .c (.w v) :: l, h, e, he => by
    simp only [isW, Bool.and_eq_true, Nat.beq_eq] at h
    cases e with
    | zero => rw [h.1]; rfl
    | succ e => exact isW_get (l := l) h.2 e (Nat.lt_of_succ_lt_succ he)

theorem get_range (f : Nat → E) {e : Nat} (he : e < 16) : Z.Y.get ((List.range 16).map f) e = f e := by
  rw [Z.Y.get, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range he]; rfl

/-- Places `k < n`, at `off k` from `p`. -/
def cells (A : Nat → Addr) (n : Nat) : List Region := (List.range n).map fun k => ⟨A k, 32⟩

theorem mem_cells {A : Nat → Addr} {n k : Nat} (h : k < n) : (⟨A k, 32⟩ : Region) ∈ cells A n :=
  List.mem_map.mpr ⟨k, List.mem_range.mpr h, rfl⟩

/-- What a run needs: the table, `rax` at row `w`, and `n` places to store to, at `A k`. -/
structure Ctx (w n : Nat) (c : Nat → MemOp) (A : Nat → Addr) (s₀ : State) : Prop where
  r9 : s₀.gpr .r9 = s₀.syms yTbl
  rax : s₀.gpr .rax = BitVec.ofNat 64 (32 * w)
  ea : ∀ k < n, ∀ s : State, s.gpr = s₀.gpr → s.ea (c k) = A k
  sep : ∀ j < n, ∀ k < n, j ≠ k → (⟨A j, 32⟩ : Region).Disjoint ⟨A k, 32⟩
  wr : ∀ k < n, InRegions s₀.wr (A k) 32

/-- The terms `σ` hold of `s`, from a state `s₀`. -/
structure Rel (L : Nat → Poly) (P : Nat → Nat → Zq) (n : Nat) (A : Nat → Addr) (s₀ : State) (σ : Z.St) (s : State) : Prop where
  reg : ∀ r, ∀ e < 16, Hold L P (Z.Y.get (σ.reg r) e) (wd s r e)
  out : ∀ j < n, ∀ e < 16, Hold L P (Z.Y.get (σ.mem.getD j []) e) (wordAt s.mem (A j) e)
  q : ∀ e < 16, wd s .xmm15 e = 3329#16
  len : σ.regs.length = 16
  lenm : σ.mem.length = n
  gpr : s.gpr = s₀.gpr
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  syms : s.syms = s₀.syms
  frame : Frame (cells A n) s₀.mem s.mem

section
variable {L : Nat → Poly} {P : Nat → Nat → Zq} {n w : Nat} {A : Nat → Addr} {c : Nat → MemOp} {s₀ : State} {σ : Z.St} {s s' : State}

/-- A register that becomes `v`. -/
theorem Rel.set1 (h : Rel L P n A s₀ σ s) {d : XReg} {v : Ws} (hs : Same [d] s s') (hd : d ≠ .xmm15)
    (hv : ∀ e < 16, Hold L P (Z.Y.get v e) (wd s' d e)) : Rel L P n A s₀ (σ.set d v) s' where
  reg r e he := by
    rw [Z.reg_set h.len]
    split
    · rename_i hr; subst hr; exact hv e he
    · rename_i hr; rw [hs.other r (by simpa using hr) e he]; exact h.reg r e he
  out j hj e he := by rw [hs.mem]; exact h.out j hj e he
  q e he := by rw [hs.other _ (by simpa using hd.symm) e he]; exact h.q e he
  len := by rw [Z.St.set, List.length_set]; exact h.len
  lenm := h.lenm
  gpr := hs.gpr.trans h.gpr
  rd := hs.rd.trans h.rd
  wr := hs.wr.trans h.wr
  syms := hs.syms.trans h.syms
  frame := by rw [hs.mem]; exact h.frame

/-- `set1`, and `t` is forgotten. -/
theorem Rel.set2 (h : Rel L P n A s₀ σ s) {d t : XReg} {v : Ws} (hs : Same [d, t] s s') (hd : d ≠ .xmm15) (ht : t ≠ .xmm15)
    (hv : ∀ e < 16, Hold L P (Z.Y.get v e) (wd s' d e)) : Rel L P n A s₀ ((σ.set t []).set d v) s' where
  reg r e he := by
    rw [Z.reg_set (by rw [Z.St.set, List.length_set]; exact h.len), Z.reg_set h.len]
    split
    · rename_i hr; subst hr; exact hv e he
    · split
      · trivial
      · rename_i hr hr2; rw [hs.other r (by simp [hr, hr2]) e he]; exact h.reg r e he
  out j hj e he := by rw [hs.mem]; exact h.out j hj e he
  q e he := by rw [hs.other _ (by simp [hd.symm, ht.symm]) e he]; exact h.q e he
  len := by simp only [Z.St.set, List.length_set]; exact h.len
  lenm := h.lenm
  gpr := hs.gpr.trans h.gpr
  rd := hs.rd.trans h.rd
  wr := hs.wr.trans h.wr
  syms := hs.syms.trans h.syms
  frame := by rw [hs.mem]; exact h.frame

theorem step_ok {R : Rules} (hR : R.Ok L P) (hc : Ctx w n c A s₀) {σ' : Z.St} {i : Op} (hi : Op.ok i = true)
    (h : step R w σ i = some σ') (hs : Rel L P n A s₀ σ s) : WP isa (.block (i.code c)) s (Rel L P n A s₀ σ') := by
  have h9 : s.gpr .r9 = s.syms yTbl := by rw [hs.gpr, hc.r9, hs.syms]
  cases i with
  | row d k =>
    simp only [step, cond_eq_ite, Nat.blt_eq] at h
    split at h <;> [skip; cases h]
    rename_i hk
    obtain rfl := Option.some.inj h
    exact WP.mono (yrow_ok hk h9) fun s' u => hs.set1 u.same (by simpa [Op.ok] using hi) fun e he => by
      rw [u.val e he]; exact Z.row_get _ _
  | rowH d k =>
    simp only [step, cond_eq_ite, Nat.blt_eq] at h
    split at h <;> [skip; cases h]
    rename_i hk
    obtain rfl := Option.some.inj h
    refine WP.mono (tbl_ok (m := { base := .r9, index := some .rax, disp := 32 * k }) hk h9 ?_) fun s' u =>
      hs.set1 u.same (by simpa [Op.ok] using hi) fun e he => by rw [u.val e he]; exact Z.row_get _ _
    simp only [State.ea, hs.gpr, hc.rax]
    rw [show BitVec.ofInt 64 (32 * (k : Int)) = BitVec.ofNat 64 (32 * k) from BitVec.ofInt_natCast .., show BitVec.ofNat 64 1 = 1#64 from rfl,
      BitVec.mul_one, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add, Nat.add_comm (32 * w)]
  | mov d a =>
    obtain rfl := Option.some.inj h
    exact wp_vop (upd_mov s d a) fun s' u => WP.block_nil (hs.set1 u.same (by simpa [Op.ok] using hi) fun e he => by
      rw [u.val e he]; exact hs.reg a e he)
  | sh x d a b =>
    obtain rfl := Option.some.inj h
    simp only [Op.code, Sh.code_eq]
    refine wp_vop (upd_sh x s d a b) fun s' u => WP.block_nil (hs.set1 u.same (by simpa [Op.ok] using hi) fun e he => ?_)
    rw [u.val e he, shL, get_range _ he]
    simp only [cond_eq_ite, Nat.blt_eq, wd2]
    split
    · rename_i h; exact hs.reg a _ h
    · split
      · rename_i h; exact hs.reg b _ (by omega_using [h])
      · trivial
  | bytes d a i =>
    simp only [step, cond_eq_ite] at h
    split at h <;> [skip; cases h]
    rename_i hk
    obtain rfl := Option.some.inj h
    refine wp_vop (upd_swap s d a i fun e he => ?_) fun s' u => WP.block_nil (hs.set1 u.same (by simpa [Op.ok] using hi) fun e he => ?_)
    · have h := hs.reg i e he
      rw [isW_get hk e (by exact he), swapW, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range he] at h
      exact h
    · rw [u.val e he]
      rcases Z.get_rolL (σ.reg a) e with h | h <;> rw [h]
      · trivial
      · exact hs.reg a _ (by omega_using [he])
  | dwords d i a =>
    simp only [step, cond_eq_ite] at h
    split at h <;> [skip; cases h]
    rename_i hk
    obtain rfl := Option.some.inj h
    refine wp_vop (upd_permd (f := fun j => 2 * (j % 4) + j / 4) s d i a fun j hj => ⟨by omega_using [hj], ?_⟩) fun s' u =>
      WP.block_nil (hs.set1 u.same (by simpa [Op.ok] using hi) fun e he => ?_)
    · have h := hs.reg i (2 * j) (by omega_using [hj])
      rw [isW_get hk (2 * j) (by change 2 * j < 16; omega_using [hj]), permW, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (by omega_using [hj])] at h
      simp only [Option.map_some, Option.getD_some, Nat.mul_mod_right, ite_true, Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at h
      exact h
    · rw [u.val e he, permL, get_range _ he]
      exact hs.reg a _ (by omega_using [he])
  | add d a b =>
    obtain rfl := Option.some.inj h
    refine wp_vop (upd_addw s d a b) fun s' u => WP.block_nil (hs.set1 u.same (by simpa [Op.ok] using hi) fun e he => ?_)
    rw [u.val e he]
    rcases Z.get_zipWith R.add (σ.reg a) (σ.reg b) e with h | h <;> rw [h]
    · trivial
    · exact hR.add _ _ _ _ (hs.reg a e he) (hs.reg b e he)
  | sub d a b =>
    obtain rfl := Option.some.inj h
    refine wp_vop (upd_subw s d a b) fun s' u => WP.block_nil (hs.set1 u.same (by simpa [Op.ok] using hi) fun e he => ?_)
    rw [u.val e he]
    rcases Z.get_zipWith R.sub (σ.reg a) (σ.reg b) e with h | h <;> rw [h]
    · trivial
    · exact hR.sub _ _ _ _ (hs.reg a e he) (hs.reg b e he)
  | mt b t z zn =>
    obtain rfl := Option.some.inj h
    simp only [Op.ok, Bool.and_eq_true, bne_iff_ne] at hi
    refine WP.mono (mt_ok (zn := zn) hi.1.1.1 hi.1.1.2 hi.1.2 hi.2 hs.q) fun s' ⟨u, hv⟩ => hs.set2 u hi.1.1.2 hi.2 fun e he => ?_
    rcases Z.get_mtL R (σ.reg b) (σ.reg z) (σ.reg zn) e with h | h <;> rw [h]
    · trivial
    · rcases Z.prE_ne (R := R) (a := Z.Y.get (σ.reg b) e) (z := Z.Y.get (σ.reg z) e) (n := Z.Y.get (σ.reg zn) e) with h | ⟨k, hz, hn, h⟩ <;> rw [h]
      · trivial
      · have ez := hs.reg z e he
        have en := hs.reg zn e he
        rw [hz] at ez; rw [hn] at en
        have ez : wd s z e = BitVec.ofNat 16 (Cst.z k).val := ez
        rw [hv e he (by rw [ez]; exact en.trans (Z.zn_val k)), ez, show BitVec.ofNat 16 (Cst.z k).val = zw (κ k) from (Z.zw_κ k).symm]
        exact hR.pr _ _ _ (hs.reg b e he)
  | st k r =>
    simp only [step, cond_eq_ite, Nat.blt_eq, hs.lenm] at h
    split at h <;> [skip; cases h]
    rename_i hk
    obtain rfl := Option.some.inj h
    have ha : s.ea (c k) = A k := hc.ea k hk s hs.gpr
    refine WP.mono (yst_ok (by rw [ha, hs.wr]; exact hc.wr k hk)) fun s' h => ?_
    subst h
    rw [ha]
    have hf : Frame [⟨A k, 32⟩] s.mem (s.mem.writeW (A k) (s.ymm r)) :=
      (Frame.refl [⟨A k, 32⟩] s.mem).writeW (w := 256) (List.mem_singleton_self _) (s.ymm r) (Region.contains_self _ _)
    exact {
      reg := hs.reg
      out := fun j hj e he => by
        rw [List.getD_eq_getElem?_getD]
        by_cases h : k = j
        · subst h
          rw [List.getElem?_set_self (by rw [hs.lenm]; exact hj)]
          dsimp only
          rw [wordAt_yst _ _ _ _ he]; exact hs.reg r e he
        · rw [List.getElem?_set_ne h, ← List.getD_eq_getElem?_getD]
          dsimp only
          rw [word_keep hf (fun R hR => by rw [List.mem_singleton.mp hR]; exact hc.sep j hj k hk (Ne.symm h)) he]
          exact hs.out j hj e he
      q := hs.q
      len := hs.len
      lenm := by simp only [List.length_set, hs.lenm]
      gpr := hs.gpr
      rd := hs.rd
      wr := hs.wr
      syms := hs.syms
      frame := hs.frame.trans (hf.mono fun R hR => by rw [List.mem_singleton.mp hR]; exact mem_cells hk) }

theorem steps_ok {R : Rules} (hR : R.Ok L P) (hc : Ctx w n c A s₀) : ∀ {l : List Op} {σ σ' : Z.St} {s : State}, l.all Op.ok = true →
    steps R w σ l = some σ' → Rel L P n A s₀ σ s → WP isa (.block (codeOf c l)) s (Rel L P n A s₀ σ')
  | [], _, _, _, _, h, hs => by cases h; exact WP.block_nil hs
  | i :: l, σ, σ', s, ho, h, hs => by
    obtain ⟨σ1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    rw [List.all_cons, Bool.and_eq_true] at ho
    rw [codeOf, List.flatMap_cons, WP.block_append_iff]
    exact WP.mono (step_ok hR hc ho.1 h1 hs) fun s1 hs1 => steps_ok hR hc ho.2 h2 hs1

end

/-! ## Loops -/

open Z (One add_ok sub_ok cnt_ok mov_ok Fac)
open VG.Proof.MlKem.X86_64 (Rep wordAt wAddr pR zw Keep)

theorem One.wd {r : Reg} {v : BitVec 64} {s s' : State} (o : One r v s s') (x : XReg) : ∀ e < 16, wd s' x e = wd s x e := fun e he => by
  have h : ∀ t : State, t.zword x e = NttR.wd t x e := fun t => by
    rw [State.zword, State.zlane, ifp (by omega_using [he])]; rfl
  rw [← h, ← h]; exact o.zw x e

theorem Consts.one {l : List (XReg × Nat)} {r : Reg} {v : BitVec 64} {s s' : State} (h : Consts l s) (o : One r v s s') : Consts l s' :=
  fun p hp e he => (One.wd o _ e he).trans (h p hp e he)

theorem cmp_ok (s : State) (r : Reg) {c : Nat} (hc : c < 2 ^ 31) : WP isa (.block [.alu .cmp r (.imm (BitVec.ofNat 32 c))]) s fun s' =>
    One r (s.gpr r) s s' ∧ s'.zf = some (s.gpr r - BitVec.ofNat 64 c == 0) := by
  rw [← sx_ofNat hc]
  vrunm
  exact ⟨by simp only [RegUpd.gpr_setFlags], ⟨fun r' _ => by simp only [RegUpd.gpr_setFlags], rfl, rfl⟩, rfl, fun _ _ => rfl, rfl⟩

/-- A loop with `rax` from 0 in steps of `w`. -/
theorem axLoop_ok {w N : Nat} (hN : 1 ≤ N) (hw : 1 ≤ w) (hwN : w * N < 2 ^ 31) {body : List Instr} (I : Nat → State → Prop)
    (hI : ∀ i v s s', One .rax v s s' → I i s → I i s')
    (hc : ∀ i < N, ∀ s, I i s → s.gpr .rax = BitVec.ofNat 64 (w * i) →
      WP isa (.block body) s fun s' => I (i + 1) s' ∧ s'.gpr .rax = s.gpr .rax) {s : State} (h0 : I 0 s) :
    WP isa (axLoop w N body) s (I N) := by
  refine WP.seq (WP.mono (cnt_ok s .rax (n := 0) (by decide)) fun s1 o => ?_)
  refine WP.loop (M := isa) (fun n s => ∃ i, n = N - i ∧ i < N ∧ I i s ∧ s.gpr .rax = BitVec.ofNat 64 (w * i)) ?_ N s1
    ⟨0, rfl, hN, hI _ _ _ _ o h0, o.val⟩
  rintro n s ⟨i, rfl, hi, h, hr⟩
  have hle : w * (i + 1) ≤ w * N := Nat.mul_le_mul_left w hi
  have hw31 : w < 2 ^ 31 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right w hN) hwN
  refine WP.block_append_iff.mpr (WP.mono (hc i hi s h hr) fun s2 ⟨h2, r2⟩ => ?_)
  refine (WP.block_append_iff (M := isa) (l₁ := ([.alu .add .rax (.imm (BitVec.ofNat 32 w))] : List Instr))).mpr
    (WP.mono (add_ok s2 .rax hw31) fun s3 o3 => WP.mono (cmp_ok s3 .rax hwN) fun s4 ⟨o4, z4⟩ => ?_)
  have h4 : I (i + 1) s4 := hI _ _ _ _ o4 (hI _ _ _ _ o3 h2)
  have r3 : s3.gpr .rax = BitVec.ofNat 64 (w * (i + 1)) := by rw [o3.val, r2, hr, ← BitVec.ofNat_add, Nat.mul_succ]
  have r4 : s4.gpr .rax = BitVec.ofNat 64 (w * (i + 1)) := o4.val.trans r3
  have hz : (BitVec.ofNat 64 (w * (i + 1)) - BitVec.ofNat 64 (w * N) == 0) = decide (i + 1 = N) := by
    by_cases he : i + 1 = N
    · rw [he, BitVec.sub_self, decide_eq_true rfl]; rfl
    · have hlt : w * (i + 1) < w * N := Nat.mul_lt_mul_of_pos_left (by omega_using [hi, he]) hw
      rw [decide_eq_false he, beq_eq_false_iff_ne]
      intro h
      have h := congrArg BitVec.toNat h
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h
      change _ = 0 at h
      omega_using [h, hlt, hwN]
  have hev : isa.eval .ne s4 = some (!decide (i + 1 = N)) := by
    simp only [eval, z4, r3, hz, Option.map_some]
  by_cases he : i + 1 = N
  · exact .inl ⟨by rw [hev, decide_eq_true he]; rfl, he ▸ h4⟩
  · exact .inr ⟨by rw [hev, decide_eq_false he]; rfl, N - (i + 1), by omega_using [hi], i + 1, rfl, by omega_using [hi, he], h4, r4⟩

/-! ## A pass over a polynomial -/

/-- The registers `cs` hold rows of the table, and the first `m` of `regs0` the words `g`. -/
def sets (cs : List (XReg × Nat)) (m : Nat) (g : Nat → Nat → E) : List (XReg × Ws) :=
  (List.range m).map (fun b => (regs0.at b, (List.range 16).map (g b))) ++ cs.map fun p => (p.1, (rows.getD p.2 []).map .c)

def start (n : Nat) (l : List (XReg × Ws)) : Z.St :=
  l.foldl (fun σ p => σ.set p.1 p.2) ⟨List.replicate 16 [], List.replicate n []⟩

/-- The constants are where they were, and place `j` has the words `f j`. -/
def outOk (cs : List (XReg × Nat)) (n : Nat) (f : Nat → Nat → E) : Option Z.St → Bool
  | some σ => ((List.range n).all fun j => (List.range 16).all fun e => Z.Y.get (σ.mem.getD j []) e == f j e) &&
      cs.all fun p => (List.range 16).all fun e => Z.Y.get (σ.reg p.1) e == .c ((rows.getD p.2 []).getD e default)
  | none => false

/-- The constants of a pass are not where it has its words. -/
def csOk (cs : List (XReg × Nat)) : Bool := cs.all fun p => p.1 != .xmm15 && !(regs0.take 8).contains p.1

section
variable {L : Nat → Poly} {P : Nat → Nat → Zq} {n w : Nat} {A : Nat → Addr} {c : Nat → MemOp} {s₀ s s' : State}

theorem start_ok {l : List (XReg × Ws)} {σ : Z.St} (h : Rel L P n A s₀ σ s)
    (hl : ∀ p ∈ l, p.1 ≠ .xmm15 ∧ ∀ e < 16, Hold L P (Z.Y.get p.2 e) (wd s p.1 e)) :
    Rel L P n A s₀ (l.foldl (fun σ p => σ.set p.1 p.2) σ) s := by
  induction l generalizing σ with
  | nil => exact h
  | cons p l ih =>
    exact ih (h.set1 (Same.refl _ _) (hl p List.mem_cons_self).1 (hl p List.mem_cons_self).2)
      fun p' h' => hl p' (List.mem_cons_of_mem _ h')

theorem junk_get (n j e : Nat) : Z.Y.get ((List.replicate n ([] : Ws)).getD j []) e = .junk := by
  have h : (List.replicate n ([] : Ws)).getD j [] = [] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  rw [h]; rfl

theorem regs0_inj : ∀ b < 8, ∀ b' < 8, regs0.at b = regs0.at b' → b = b' := by decide
theorem regs0_mem : ∀ b < 8, regs0.at b ∈ regs0.take 8 := by decide

theorem loads_ok {c : Nat → MemOp} {B : Nat → Addr} (hB : ∀ s' : State, s'.gpr = s.gpr → ∀ b < 8, s'.ea (c b) = B b) : ∀ {m : Nat}, m ≤ 8 →
    (∀ b < m, InRegions (s.rd ++ s.wr) (B b) 32) → WP isa (.block ((List.range m).map fun b => yld (regs0.at b) (c b))) s fun s' =>
      Same (regs0.take 8) s s' ∧ ∀ b < m, ∀ e < 16, wd s' (regs0.at b) e = wordAt s.mem (B b) e
  | 0, _, _ => WP.block_nil ⟨Same.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | m + 1, hm, hr => by
    rw [List.range_succ, List.map_append, WP.block_append_iff]
    refine WP.mono (loads_ok hB (Nat.le_of_succ_le hm) fun b hb => hr b (Nat.lt_succ_of_lt hb)) fun s1 ⟨h1, v1⟩ => ?_
    have ha : s1.ea (c m) = B m := hB s1 h1.gpr m hm
    refine WP.mono (yld_ok (s := s1) (by rw [ha, h1.rd, h1.wr]; exact hr m (Nat.lt_succ_self m))) fun s2 u2 => ?_
    refine ⟨(h1.trans u2.same).mono fun r hr => ?_, fun b hb e he => ?_⟩
    · rcases List.mem_append.mp hr with h | h
      · exact h
      · rw [List.mem_singleton.mp h]; exact regs0_mem m hm
    · by_cases h : b = m
      · subst h
        rw [u2.val e he, ha, h1.mem]
      · rw [u2.other _ (fun h' => h (regs0_inj _ (by omega_using [hb, hm]) _ hm h')) e he, v1 b (by omega_using [hb, h]) e he]

/-- What a step leaves: `q`, the constants, and all but the registers and the memory at `W`. -/
structure Kept (cs : List (XReg × Nat)) (W : List Region) (s s' : State) : Prop where
  q : ∀ e < 16, wd s' .xmm15 e = 3329#16
  cs : Consts cs s'
  gpr : s'.gpr = s.gpr
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  syms : s'.syms = s.syms
  frame : Frame W s.mem s'.mem

/-- Loads of `m` registers from `B`, and the code `l` on them, which stores `n` to `A`. -/
theorem iter_ok {R : Rules} (hR : R.Ok L P) {l : List Op} (ho : l.all Op.ok = true) {cs : List (XReg × Nat)} {m : Nat} (hm : m ≤ 8)
    (hcs : csOk cs = true) {f g : Nat → Nat → E} (hr : outOk cs n f (steps R w (start n (sets cs m g)) l) = true)
    (hc : Ctx w n c A s) (hq : ∀ e < 16, wd s .xmm15 e = 3329#16) (hk : Consts cs s) {c' : Nat → MemOp} {B : Nat → Addr}
    (hB : ∀ s' : State, s'.gpr = s.gpr → ∀ b < 8, s'.ea (c' b) = B b) (hB' : ∀ b < m, InRegions (s.rd ++ s.wr) (B b) 32)
    (hg : ∀ b < m, ∀ e < 16, Hold L P (g b e) (wordAt s.mem (B b) e)) :
    WP isa (.block ((List.range m).map (fun b => yld (regs0.at b) (c' b)) ++ codeOf c l)) s fun s' =>
      (∀ j < n, ∀ e < 16, Hold L P (f j e) (wordAt s'.mem (A j) e)) ∧ Kept cs (cells A n) s s' := by
  obtain ⟨σ, hσ, hr⟩ : ∃ σ, steps R w (start n (sets cs m g)) l = some σ ∧ outOk cs n f (some σ) = true := by
    cases h : steps R w (start n (sets cs m g)) l with
    | none => rw [h] at hr; exact Bool.noConfusion hr
    | some σ => exact ⟨σ, rfl, by rw [← h]; exact hr⟩
  have hcs := fun p hp => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hcs p hp))
  refine WP.block_append_iff.mpr (WP.mono (loads_ok hB hm hB') fun s1 ⟨h1, v1⟩ => ?_)
  have hc1 : Ctx w n c A s1 := ⟨by rw [h1.gpr, h1.syms]; exact hc.r9, by rw [h1.gpr]; exact hc.rax,
    fun k hk s' h => hc.ea k hk s' (h.trans h1.gpr), hc.sep, by rw [h1.wr]; exact hc.wr⟩
  have h0 : Rel L P n A s1 ⟨List.replicate 16 [], List.replicate n []⟩ s1 := {
    reg := fun r e he => by rw [Z.St.reg, junk_get]; trivial
    out := fun j hj e he => by rw [show Z.Y.get _ e = E.junk from junk_get n j e]; trivial
    q := fun e he => by rw [h1.other _ (by decide) e he]; exact hq e he
    len := rfl
    lenm := List.length_replicate
    gpr := rfl, rd := rfl, wr := rfl, syms := rfl, frame := Frame.refl _ _ }
  have hk1 : Consts cs s1 := hk.same h1 fun p hp => by simpa using (hcs p hp).2
  refine WP.mono (steps_ok hR hc1 ho hσ (start_ok h0 fun p hp => ?_)) fun s2 h2 => ?_
  · rcases List.mem_append.mp hp with h | h
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
      have hb := List.mem_range.mp hb
      refine ⟨?_, fun e he => ?_⟩
      · have : ∀ b < 8, regs0.at b ≠ .xmm15 := by decide
        exact this b (Nat.lt_of_lt_of_le hb hm)
      · dsimp only
        rw [get_range _ he, v1 b hb e he]; exact hg b hb e he
    · obtain ⟨p, hp', rfl⟩ := List.mem_map.mp h
      refine ⟨by simpa using (hcs p hp').1, fun e he => ?_⟩
      dsimp only
      rw [hk1 p hp' e he]; exact Z.row_get _ _
  · simp only [outOk, Bool.and_eq_true] at hr
    refine ⟨fun j hj e he => ?_, h2.q, fun p hp e he => ?_, h2.gpr.trans h1.gpr, h2.rd.trans h1.rd, h2.wr.trans h1.wr,
      h2.syms.trans h1.syms, by rw [← h1.mem]; exact h2.frame⟩
    · have h := List.all_eq_true.mp (List.all_eq_true.mp hr.1 j (List.mem_range.mpr hj)) e (List.mem_range.mpr he)
      rw [← eq_of_beq h]
      exact h2.out j hj e he
    · have h := List.all_eq_true.mp (List.all_eq_true.mp hr.2 p hp) e (List.mem_range.mpr he)
      have h2 := h2.reg p.1 e he
      rw [eq_of_beq h] at h2
      exact h2

end

/-- The words of a polynomial at `p`. -/
abbrev wR (p : Addr) : Region := ⟨p, 512⟩

/-- Cell `i` of the words at `p`. -/
abbrev cell (p : Addr) (i : Nat) : Addr := p + BitVec.ofNat 64 (32 * i)

theorem cell_word (m : Mem) (p : Addr) (i e : Nat) : wordAt m (cell p i) e = wordAt m p (16 * i + e) := by
  rw [cell, show 32 * i = 2 * (16 * i) by omega_using [], Z.wordAt_off]

/-- `m` cells in, `n` cells out, in each of `K` iterations: where they are, and what they hold. -/
structure Pass where
  (K m n N w : Nat)
  (ic oc : Nat → Nat → Nat)
  (g f : Nat → Nat → E)
  cs : List (XReg × Nat)
  l : List Op

/-- All that is decided about a pass. -/
def Pass.ok (R : Rules) (T : Pass) : Bool :=
  T.l.all Op.ok && csOk T.cs && Nat.ble T.m 8 && Nat.ble 1 T.K && Nat.ble 1 T.w && Nat.ble (32 * T.w * T.K) 100000 && Nat.ble T.N 32 &&
  (List.range T.K).all fun i =>
    outOk T.cs T.n (fun j e => T.f (T.oc i j) e) (steps R (T.w * i) (start T.n (sets T.cs T.m fun b e => T.g (T.ic i b) e)) T.l) &&
    ((List.range T.m).all fun b => Nat.blt (T.ic i b) 16) &&
    (List.range T.n).all fun j => Nat.blt (T.oc i j) T.N &&
      (List.range T.K).all fun i' => (List.range T.n).all fun j' =>
        (Nat.beq i i' && Nat.beq j j') || !Nat.beq (T.oc i j) (T.oc i' j')

/-- No cell is stored to before it is loaded. -/
def Pass.inPlace (T : Pass) : Bool :=
  (List.range T.K).all fun i => (List.range T.K).all fun i' => Nat.ble i' i ||
    (List.range T.n).all fun j => (List.range T.m).all fun b => !Nat.beq (T.oc i j) (T.ic i' b)

/-- After `i` iterations from `s₀`: `D i` in `r`. -/
structure PInv (L : Nat → Poly) (P : Nat → Nat → Zq) (T : Pass) (p o : Addr) (r : Reg) (D : Nat → Addr) (s₀ : State) (i : Nat) (s : State) :
    Prop where
  keep : Keep [.rax, r] s₀ s
  syms : s.syms = s₀.syms
  ptr : s.gpr r = D i
  q : ∀ e < 16, wd s .xmm15 e = 3329#16
  cs : Consts T.cs s
  frame : Frame [⟨o, 32 * T.N⟩] s₀.mem s.mem
  todo : ∀ i' < T.K, i ≤ i' → ∀ b < T.m, ∀ e < 16, Hold L P (T.g (T.ic i' b) e) (wordAt s.mem p (16 * T.ic i' b + e))
  done : ∀ i' < i, ∀ j < T.n, ∀ e < 16, Hold L P (T.f (T.oc i' j) e) (wordAt s.mem o (16 * T.oc i' j + e))

theorem pass_ok {R : Rules} {L : Nat → Poly} {P : Nat → Nat → Zq} (hR : R.Ok L P) {T : Pass} (hT : T.ok R = true) {s₀ : State}
    {p o : Addr} {r : Reg} (hr9 : r ≠ .r9) (hrax : r ≠ .rax) {D : Nat → Addr} (hD : s₀.gpr r = D 0) {ex : List Instr} {c c' : Nat → MemOp}
    (hex : ∀ i < T.K, ∀ s, s.gpr r = D i → WP isa (.block ex) s (One r (D (i + 1)) s))
    (hc' : ∀ i < T.K, ∀ s : State, (∀ r' ∉ [Reg.rax, r], s.gpr r' = s₀.gpr r') → s.gpr r = D i → s.gpr .rax = BitVec.ofNat 64 (32 * T.w * i) →
      ∀ b < 8, s.ea (c' b) = cell p (T.ic i b))
    (hc : ∀ i < T.K, ∀ s : State, (∀ r' ∉ [Reg.rax, r], s.gpr r' = s₀.gpr r') → s.gpr r = D i → s.gpr .rax = BitVec.ofNat 64 (32 * T.w * i) →
      ∀ j < T.n, s.ea (c j) = cell o (T.oc i j))
    (h9 : s₀.gpr .r9 = s₀.syms yTbl) (hq : ∀ e < 16, wd s₀ .xmm15 e = 3329#16) (hcs : Consts T.cs s₀)
    (hp : Covers [wR p] (s₀.rd ++ s₀.wr)) (ho : Covers [⟨o, 32 * T.N⟩] s₀.wr)
    (hs : (p = o ∧ T.inPlace = true) ∨ (wR p).Disjoint ⟨o, 32 * T.N⟩)
    (hg : ∀ i < 16, ∀ e < 16, Hold L P (T.g i e) (wordAt s₀.mem p (16 * i + e))) :
    WP isa (axLoop (32 * T.w) T.K ((List.range T.m).map (fun b => yld (regs0.at b) (c' b)) ++ codeOf c T.l ++ ex)) s₀
      (PInv L P T p o r D s₀ T.K) := by
  simp only [Pass.ok, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.ble_eq, Nat.blt_eq, Bool.or_eq_true, Bool.not_eq_true',
    Nat.beq_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hT
  have hne : ∀ {a b : Nat}, a.beq b = false → a ≠ b := fun h h' => by rw [h', Nat.beq_refl] at h; exact Bool.noConfusion h
  refine axLoop_ok h4 (Nat.mul_pos (by decide) h5) (Nat.lt_of_le_of_lt h6 (by decide)) (PInv L P T p o r D s₀) (fun i v s s' a h => {
      keep := (h.keep.trans a.keep).mono (by simp)
      syms := a.syms.trans h.syms
      ptr := by rw [a.keep.gpr (by simpa using hrax)]; exact h.ptr
      q := fun e he => (One.wd a _ e he).trans (h.q e he)
      cs := h.cs.one a
      frame := by rw [a.mem]; exact h.frame
      todo := by rw [a.mem]; exact h.todo
      done := by rw [a.mem]; exact h.done }) (fun i hi s h hr => ?_) {
    keep := Keep.refl _ _, syms := rfl, ptr := hD, q := hq, cs := hcs, frame := Frame.refl _ _
    todo := fun i' hi' _ b hb e he => hg _ ((h8 i' hi').1.2 b hb) e he
    done := fun _ h => absurd h (Nat.not_lt_zero _) }
  obtain ⟨⟨hrun, hic⟩, hoc⟩ := h8 i hi
  have hcell : ∀ j < T.n, (⟨o, 32 * T.N⟩ : Region).Contains (cell o (T.oc i j)) 32 := fun j hj =>
    Offset.contains_base _ (by have := (hoc j hj).1; omega_using [this]) (by have := (hoc j hj).1; omega_using [this, h7])
  have hx : Ctx (T.w * i) T.n c (fun j => cell o (T.oc i j)) s := {
    r9 := by rw [h.keep.gpr (by simp [Ne.symm hr9]), h.syms]; exact h9
    rax := by rw [hr, Nat.mul_assoc]
    ea := fun k hk s' e => hc i hi s' (fun r hr => by rw [e]; exact h.keep.gpr hr) (by rw [e]; exact h.ptr) (by rw [e]; exact hr) k hk
    sep := fun j hj k hk hjk => by
      have hn : T.oc i j ≠ T.oc i k := ((hoc j hj).2 i hi k hk).elim (fun h => absurd h.2 hjk) hne
      have a := (hoc j hj).1
      have b := (hoc k hk).1
      exact Offset.disjoint _ (by omega_using [hn]) (by omega_using [a, h7]) (by omega_using [b, h7])
    wr := fun k hk => by rw [h.keep.2.2]; exact ho _ _ ⟨_, List.mem_singleton_self _, hcell k hk⟩ }
  have hin : ∀ b < T.m, InRegions (s.rd ++ s.wr) (cell p (T.ic i b)) 32 := fun b hb => by
    have a := hic b hb
    rw [h.keep.2.1, h.keep.2.2]
    exact hp _ _ ⟨_, List.mem_singleton_self _, Offset.contains_base _ (by omega_using [a]) (by omega_using [a])⟩
  refine WP.block_append_iff.mpr (WP.mono (iter_ok hR (List.all_eq_true.mpr h1) h3 h2 hrun hx h.q h.cs
    (fun s' e b hb => hc' i hi s' (fun r hr => by rw [e]; exact h.keep.gpr hr) (by rw [e]; exact h.ptr) (by rw [e]; exact hr) b hb) hin
    fun b hb e he => by rw [cell_word]; exact h.todo i hi (Nat.le_refl i) b hb e he) fun s1 ⟨v1, k1⟩ => ?_)
  refine WP.mono (hex i hi s1 (by rw [k1.gpr]; exact h.ptr)) fun s2 a2 => ⟨?_, by rw [a2.keep.gpr (by simpa using Ne.symm hrax), k1.gpr]⟩
  exact {
    keep := (h.keep.trans ((show Keep [] s s1 from ⟨fun r _ => by rw [k1.gpr], k1.rd, k1.wr⟩).trans a2.keep)).mono (by simp)
    syms := a2.syms.trans (k1.syms.trans h.syms)
    ptr := a2.val
    q := fun e he => (One.wd a2 _ e he).trans (k1.q e he)
    cs := k1.cs.one a2
    frame := by
      rw [a2.mem]
      refine h.frame.trans (k1.frame.sub fun R hR => ?_)
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hR
      have := (hoc j (List.mem_range.mp hj)).1
      exact ⟨_, List.mem_singleton_self _, Offset.sub_base _ (by omega_using [this])⟩
    todo := fun i' hi' hle b hb e he => by
      have a := (h8 i' hi').1.2 b hb
      rw [a2.mem, ← cell_word, word_keep k1.frame (fun R hR => ?_) he, cell_word]
      · exact h.todo i' hi' (Nat.le_of_succ_le hle) b hb e he
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hR
        have hj := List.mem_range.mp hj
        have a' := (hoc j hj).1
        rcases hs with ⟨rfl, hs⟩ | hs
        · simp only [Pass.inPlace, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq] at hs
          have hn := hne ((hs i hi i' hi').resolve_left (by omega_using [hle]) j hj b hb)
          exact Offset.disjoint _ (by omega_using [hn]) (by omega_using [a]) (by omega_using [a', h7])
        · exact (hs.sub_left (Offset.sub_base _ (by omega_using [a]))).sub_right (Offset.sub_base _ (by omega_using [a']))
    done := fun i' hi' j hj e he => by
      rw [a2.mem, ← cell_word]
      by_cases hii : i' = i
      · subst hii; exact v1 j hj e he
      · have hi'' : i' < i := by omega_using [hi', hii]
        have a := ((h8 i' (Nat.lt_trans hi'' hi)).2 j hj).1
        rw [word_keep k1.frame (fun R hR => ?_) he, cell_word]
        · exact h.done i' hi'' j hj e he
        · obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hR
          have hj' := List.mem_range.mp hj'
          have a' := (hoc j' hj').1
          have hn : T.oc i j' ≠ T.oc i' j := ((hoc j' hj').2 i' (Nat.lt_trans hi'' hi) j hj).elim (fun h => absurd h.1.symm hii) hne
          exact Offset.disjoint _ (by omega_using [hn]) (by omega_using [a, h7]) (by omega_using [a', h7]) }

/-! ## The transforms -/

abbrev gCs : List (XReg × Nat) := [(.xmm10, 1), (.xmm11, 3), (.xmm12, 4)]

/-- The coefficients of a cell, all `t`. -/
def cw (t : Nat → E) (i e : Nat) : E := t (16 * i + e)

/-- The passes of `NTT`: the first layer, and the others. -/
def pF1 (cs : List (XReg × Nat)) : Pass where
  K := 8
  m := 2
  n := 2
  N := 16
  w := 1
  ic i b := i + 8 * b
  oc i j := i + 8 * j
  g := cw (.v 1 0)
  f := cw (.v 2 1)
  cs := (.xmm13, 11) :: (.xmm14, 12) :: cs
  l := fwd1

def pG : Pass where
  K := 2
  m := 8
  n := 16
  N := 32
  w := 54
  ic i b := 8 * i + b
  oc i j := bif Nat.blt j 8 then 8 * i + j else 8 + 8 * i + j
  g := cw (.v 2 1)
  f i e := bif Nat.blt i 16 then .m (bif Nat.beq (e % 2) 0 then 131 else 132 + 8 * i + e / 2) (16 * i + e)
    else .m 131 (16 * (i - 16) + (e + 1 - 2 * (e % 2)))
  cs := gCs
  l := Y.fwdG

def pW : Pass where
  K := 2
  m := 8
  n := 8
  N := 16
  w := 54
  ic i b := 8 * i + b
  oc i j := 8 * i + j
  g := cw (.v 2 1)
  f := cw (.v 8 7)
  cs := []
  l := Y.fwdW

/-- The words of a cell between the two passes of `NTT⁻¹`. -/
def mid (i e : Nat) : E := .v ([1, 4, 2, 2, 1, 1, 1, 1].getD (i % 8) 0) 6 (16 * i + (2 * (e / 4 + 4 * (e / 2 % 2)) + e % 2))

def pI6 : Pass where
  K := 2
  m := 8
  n := 8
  N := 16
  w := 38
  ic i b := 8 * i + b
  oc i j := 8 * i + j
  g := cw (.v 1 0)
  f := mid
  cs := [(.xmm11, 5), (.xmm12, 6)]
  l := inv6

def pI1 : Pass where
  K := 8
  m := 2
  n := 2
  N := 16
  w := 1
  ic i b := i + 8 * b
  oc i j := i + 8 * j
  g := mid
  f := cw (.m 129)
  cs := [(.xmm10, 2), (.xmm11, 7), (.xmm12, 8), (.xmm13, 9), (.xmm14, 10)]
  l := inv1

kernel_fn steps fwdR, steps invR

theorem pF1_ok : (pF1 []).ok fwdR = true ∧ (pF1 gCs).ok fwdR = true ∧ (pF1 []).inPlace = true := by lit_decide
theorem pG_ok : pG.ok fwdR = true ∧ pG.inPlace = true := by lit_decide
theorem pW_ok : pW.ok fwdR = true ∧ pW.inPlace = true := by lit_decide
theorem pI6_ok : pI6.ok invR = true ∧ pI6.inPlace = true := by lit_decide
theorem pI1_ok : pI1.ok invR = true ∧ pI1.inPlace = true := by lit_decide

theorem ea_ax (s : State) (r : Reg) {w i : Nat} (hr : s.gpr .rax = BitVec.ofNat 64 (32 * w * i)) (o : Nat) :
    s.ea (ax r o) = s.gpr r + BitVec.ofNat 64 (o + 32 * w * i) := by
  simp only [State.ea, ax, hr]
  rw [show BitVec.ofInt 64 (o : Int) = BitVec.ofNat 64 o from BitVec.ofInt_natCast .., show BitVec.ofNat 64 1 = 1#64 from rfl, BitVec.mul_one,
    BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]

/-- An address of `two`, in iteration `i`. -/
theorem ea_two {s : State} {r : Reg} {i b : Nat} (hr : s.gpr .rax = BitVec.ofNat 64 (32 * 1 * i)) :
    s.ea (two r b) = cell (s.gpr r) (i + 8 * b) := by
  rw [two, ea_ax s r hr, cell]
  exact congrArg _ (congrArg _ (by omega_using []))

/-- An address of `eight`, in half `i` of a polynomial at `p`. -/
theorem ea_eight {s : State} {r : Reg} {p : Addr} {i b : Nat} (hr : s.gpr r = p + BitVec.ofNat 64 (256 * i)) :
    s.ea (eight r b) = cell p (bif Nat.blt b 8 then 8 * i + b else 8 + 8 * i + b) := by
  rw [eight, ea_at, hr, cell, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine congrArg _ (congrArg _ ?_)
  simp only [cond_eq_ite, Nat.blt_eq]
  split <;> omega_using []

/-- The words of a polynomial, from those of its cells. -/
theorem of_cells {L : Nat → Poly} {P : Nat → Nat → Zq} {T : Pass} {t : Nat → E} {m : Mem} {o : Addr} (hf : T.f = cw t)
    (ij : Nat → Nat × Nat) (hij : ∀ i < 16, (ij i).1 < T.K ∧ (ij i).2 < T.n ∧ T.oc (ij i).1 (ij i).2 = i)
    (h : ∀ i' < T.K, ∀ j < T.n, ∀ e < 16, Hold L P (T.f (T.oc i' j) e) (wordAt m o (16 * T.oc i' j + e))) :
    ∀ i < 256, Hold L P (t i) (wordAt m o i) := fun i hi => by
  obtain ⟨h1, h2, h3⟩ := hij (i / 16) (by omega_using [hi])
  have := h _ h1 _ h2 (i % 16) (by omega_using [])
  rw [h3, hf, cw, show 16 * (i / 16) + i % 16 = i by omega_using []] at this
  exact this

/-- What a transform leaves, from `s`: the memory at `W`, and the registers `rs`. -/
structure Left (cs : List (XReg × Nat)) (rs : List Reg) (W : List Region) (s s' : State) : Prop where
  keep : Keep rs s s'
  syms : s'.syms = s.syms
  q : ∀ e < 16, wd s' .xmm15 e = 3329#16
  cs : Consts cs s'
  frame : Frame W s.mem s'.mem

theorem Left.one {cs : List (XReg × Nat)} {rs : List Reg} {W : List Region} {s s1 s2 : State} {r : Reg} {v : BitVec 64} (h : Left cs rs W s s1)
    (o : One r v s1 s2) (hr : r ∈ rs) : Left cs rs W s s2 where
  keep := (h.keep.trans o.keep).mono fun r' hr' => (List.mem_append.mp hr').elim id fun h => by rw [List.mem_singleton.mp h]; exact hr
  syms := o.syms.trans h.syms
  q e he := (One.wd o _ e he).trans (h.q e he)
  cs := h.cs.one o
  frame := by rw [o.mem]; exact h.frame

theorem PInv.left {L : Nat → Poly} {P : Nat → Nat → Zq} {T : Pass} {p o : Addr} {r : Reg} {D : Nat → Addr} {s₀ s : State} {i : Nat}
    (h : PInv L P T p o r D s₀ i s) : Left T.cs [.rax, r] [⟨o, 32 * T.N⟩] s₀ s := ⟨h.keep, h.syms, h.q, h.cs, h.frame⟩

theorem Consts.mono {l l' : List (XReg × Nat)} {s : State} (h : Consts l s) (hl : ∀ p ∈ l', p ∈ l) : Consts l' s := fun p hp => h p (hl p hp)

theorem len_mono {p : Addr} {n k : Nat} (h : n ≤ k) {rs : List Region} (hc : Covers [⟨p, k⟩] rs) : Covers [⟨p, n⟩] rs :=
  fun a m ⟨_, hr, h'⟩ => hc a m ⟨_, List.mem_singleton_self _, by rw [List.mem_singleton.mp hr] at h'; exact Nat.le_trans h' h⟩

section
variable {F : Poly} {s : State}

abbrev fwdL (F : Poly) : Nat → Poly := fun st => nttL st F
abbrev fwdP (F : Poly) : Nat → Nat → Zq := fun st j => κ (2 ^ st + j >>> (8 - st)) * (nttL st F)[j]!

theorem empty_ok (s : State) (r : Reg) : WP isa (.block []) s (One r (s.gpr r) s) :=
  WP.block_nil ⟨rfl, Keep.refl _ _, rfl, fun _ _ => rfl, rfl⟩

/-- The two passes of `NTT`, of which the second is `T`. -/
theorem ntt_passes {cs : List (XReg × Nat)} {T : Pass} {l : List Op} (hcs : ∀ p ∈ cs, p.1 ∉ [XReg.xmm13, .xmm14])
    (h1 : (pF1 cs).ok fwdR = true) (hT : T.ok fwdR = true) (hin : T.inPlace = true)
    (hl : T.K = 2 ∧ T.m = 8 ∧ T.w = 54 ∧ T.l = l ∧ T.g = cw (.v 2 1) ∧ T.cs = cs)
    (hi : ∀ i, (∀ b < 8, T.ic i b = 8 * i + b) ∧ ∀ j < T.n, T.oc i j = bif Nat.blt j 8 then 8 * i + j else 8 + 8 * i + j)
    (hN : 16 ≤ T.N ∧ T.N ≤ 32) {p o : Reg} (hpo : p ∉ [Reg.rax, .r9, o] ∧ o ∉ [Reg.rax, .r9]) (h9 : s.gpr .r9 = s.syms yTbl)
    (hq : ∀ e < 16, wd s .xmm15 e = 3329#16) (hk : Consts cs s) (hp : Covers [wR (s.gpr p)] (s.rd ++ s.wr))
    (ho : Covers [⟨s.gpr o, 32 * T.N⟩] s.wr) (hs : (wR (s.gpr p)).Disjoint ⟨s.gpr o, 32 * T.N⟩)
    (hF : ∀ i < 256, Rep 1 (wordAt s.mem (s.gpr p) i) F[i]!) :
    WP isa (Y.ntt l p o) s fun s' => Left cs [.rax, o] [⟨s.gpr o, 32 * T.N⟩] s s' ∧ s'.gpr o = s.gpr o + BitVec.ofNat 64 512 ∧
      ∀ i' < 2, ∀ j < T.n, ∀ e < 16, Hold (fwdL F) (fwdP F) (T.f (T.oc i' j) e) (wordAt s'.mem (s.gpr o) (16 * T.oc i' j + e)) := by
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := hl
  have hsub : Region.Sub (wR (s.gpr o)) ⟨s.gpr o, 32 * T.N⟩ := by
    have := Offset.sub_base (s.gpr o) (d := 0) (n := 512) (k := 32 * T.N) (by omega_using [hN])
    rwa [add_ofNat_zero] at this
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hpo
  refine WP.seq (WP.mono (rows_set [(.xmm13, 11), (.xmm14, 12)] (by decide) (by decide) h9) fun s1 ⟨u1, c1⟩ => ?_)
  have c1' : Consts (pF1 cs).cs s1 := fun p hp => by
    rcases List.mem_cons.mp hp with h | hp
    · exact c1 p (h ▸ List.mem_cons_self)
    rcases List.mem_cons.mp hp with h | hp
    · exact c1 p (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    · exact hk.same u1 (fun p hp => hcs p hp) p hp
  refine WP.seq (WP.mono (pass_ok (T := pF1 cs) (Z.fwd_ok F) h1 (p := s.gpr p) (o := s.gpr o) (r := o) (c := two o) (c' := two p) (ex := [])
    (D := fun _ => s.gpr o) (Ne.intro hpo.2.2) (Ne.intro hpo.2.1) (by rw [u1.gpr]) (fun i _ s h => by
      have := empty_ok s o
      rwa [h] at this) (fun i _ s2 k _ hr b _ => ?_) (fun i _ s2 _ k hr b _ => by rw [ea_two hr, k]; rfl) (by rw [u1.gpr, u1.syms]; exact h9)
    (fun e he => by rw [u1.other _ (by decide) e he]; exact hq e he) c1' (by rw [u1.rd, u1.wr]; exact hp)
    (by rw [u1.wr]; exact len_mono (by change 32 * 16 ≤ _; omega_using [hN]) ho) (.inr (hs.sub_right hsub)) fun i hi e he => by rw [u1.mem]; exact hF (16 * i + e) (by omega_using [hi, he]))
    fun s2 v2 => ?_)
  · rw [ea_two hr, k p (by simp [hpo]), u1.gpr]; rfl
  have g2 : ∀ r, r ≠ .rax → s2.gpr r = s.gpr r := fun r hr => by
    by_cases h : r = o
    · rw [h]; exact v2.ptr
    · rw [v2.keep.gpr (by simp [hr, h]), u1.gpr]
  have w2 := of_cells (T := pF1 cs) (t := .v 2 1) rfl (fun i => (i % 8, i / 8)) (fun i hi => ⟨by change i % 8 < 8; omega_using [], by
    change i / 8 < 2; omega_using [hi], by change i % 8 + 8 * (i / 8) = i; omega_using []⟩) v2.done
  have h2 := pass_ok (T := T) (Z.fwd_ok F) hT (s₀ := s2) (p := s.gpr o) (o := s.gpr o) (r := o) (c := eight o) (c' := eight o)
    (ex := [.alu .add o (.imm (BitVec.ofNat 32 256))]) (D := fun i => s.gpr o + BitVec.ofNat 64 (256 * i)) hpo.2.2 hpo.2.1
    (by rw [g2 o hpo.2.1]; exact (add_ofNat_zero _).symm)
    (fun i _ s3 h => by
      have := add_ok s3 o (c := 256) (by decide)
      rwa [h, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_succ] at this)
    (fun i _ s3 _ h _ b hb => by rw [ea_eight h, (hi i).1 b hb, Nat.blt_eq.mpr hb]; rfl)
    (fun i _ s3 _ h _ j hj => by rw [ea_eight h, (hi i).2 j hj])
    (by rw [g2 _ (by decide), v2.syms, u1.syms]; exact h9) v2.q
    (by rw [l6]; exact v2.cs.mono fun p hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
    (by rw [v2.keep.2.1, v2.keep.2.2, u1.rd, u1.wr]; exact (len_mono (by omega_using [hN]) ho).right)
    (by rw [v2.keep.2.2, u1.wr]; exact ho) (.inl ⟨rfl, hin⟩)
    (by rw [l5]; exact fun i hi e he => w2 (16 * i + e) (by omega_using [hi, he]))
  rw [l1, l2, l3, l4] at h2
  refine WP.mono h2 fun s3 v3 => ⟨?_, v3.ptr, v3.done⟩
  have L2 := v2.left
  have L3 := v3.left
  rw [l6] at L3
  exact {
    keep := (((show Keep [] s s1 from ⟨fun r _ => by rw [u1.gpr], u1.rd, u1.wr⟩).trans L2.keep).trans L3.keep).mono (by simp)
    syms := L3.syms.trans (L2.syms.trans u1.syms)
    q := L3.q
    cs := L3.cs
    frame := by
      rw [← u1.mem]
      exact (L2.frame.sub fun r hr => ⟨_, List.mem_singleton_self _, by rw [List.mem_singleton.mp hr]; exact hsub⟩).trans L3.frame }

/-- The second factor of products for `F`'s transform, and the polynomial's words. -/
theorem nttG_ok {p o : Reg} (hpo : p ∉ [Reg.rax, .r9, o] ∧ o ∉ [Reg.rax, .r9]) (h9 : s.gpr .r9 = s.syms yTbl)
    (hq : ∀ e < 16, wd s .xmm15 e = 3329#16) (hk : Consts gCs s) (hp : Covers [wR (s.gpr p)] (s.rd ++ s.wr))
    (ho : Covers [pR (s.gpr o)] s.wr) (hs : (wR (s.gpr p)).Disjoint (pR (s.gpr o)))
    (hF : ∀ i < 256, Rep 1 (wordAt s.mem (s.gpr p) i) F[i]!) :
    WP isa (Y.ntt Y.fwdG p o) s fun s' => Left gCs [.rax, o] [pR (s.gpr o)] s s' ∧ s'.gpr o = s.gpr o + BitVec.ofNat 64 512 ∧
      Fac s'.mem (s.gpr o) (VG.Spec.MlKem.ntt F) := by
  refine WP.mono (ntt_passes (T := pG) (by decide) pF1_ok.2.1 pG_ok.1 pG_ok.2 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    (fun i => ⟨fun _ _ => rfl, fun _ _ => rfl⟩) (by decide) hpo h9 hq hk hp ho hs hF) fun s' ⟨l, g, h⟩ => ⟨l, g, fun i hi => ?_⟩
  rw [ntt_eq_nttL]
  constructor
  · have h := h (i / 128) (by omega_using [hi]) (i / 16 % 8) (by change _ < 16; omega_using []) (i % 16) (by omega_using [])
    have hc : pG.oc (i / 128) (i / 16 % 8) = i / 16 := by
      simp only [pG, Nat.blt_eq.mpr (show i / 16 % 8 < 8 by omega_using []), Bool.cond_true]; omega_using []
    rw [hc, show 16 * (i / 16) + i % 16 = i by omega_using []] at h
    simp only [pG, Nat.blt_eq.mpr (show i / 16 < 16 by omega_using [hi]), Bool.cond_true, show 16 * (i / 16) + i % 16 = i by omega_using [],
      show i % 16 % 2 = i % 2 by omega_using [], show 132 + 8 * (i / 16) + i % 16 / 2 = 132 + i / 2 by omega_using []] at h
    exact h
  · have h := h (i / 128) (by omega_using [hi]) (8 + i / 16 % 8) (by change _ < 16; omega_using []) (i % 16) (by omega_using [])
    have hb : ∀ {a b : Nat}, b ≤ a → Nat.blt a b = false := fun h => Bool.eq_false_iff.mpr fun h' => absurd (Nat.blt_eq.mp h') (Nat.not_lt.mpr h)
    have hc : pG.oc (i / 128) (8 + i / 16 % 8) = 16 + i / 16 := by
      simp only [pG, hb (show 8 ≤ 8 + i / 16 % 8 by omega_using []), Bool.cond_false]; omega_using []
    rw [hc, show 16 * (16 + i / 16) + i % 16 = 256 + i by omega_using []] at h
    simp only [pG, hb (show 16 ≤ 16 + i / 16 by omega_using []), Bool.cond_false,
      show 16 * (16 + i / 16 - 16) + (i % 16 + 1 - 2 * (i % 16 % 2)) = i + 1 - 2 * (i % 2) by omega_using []] at h
    exact h

theorem nttW_ok {p o : Reg} (hpo : p ∉ [Reg.rax, .r9, o] ∧ o ∉ [Reg.rax, .r9]) (h9 : s.gpr .r9 = s.syms yTbl)
    (hq : ∀ e < 16, wd s .xmm15 e = 3329#16) (hp : Covers [wR (s.gpr p)] (s.rd ++ s.wr))
    (ho : Covers [wR (s.gpr o)] s.wr) (hs : (wR (s.gpr p)).Disjoint (wR (s.gpr o)))
    (hF : ∀ i < 256, Rep 1 (wordAt s.mem (s.gpr p) i) F[i]!) :
    WP isa (Y.ntt Y.fwdW p o) s fun s' => Left [] [.rax, o] [wR (s.gpr o)] s s' ∧ s'.gpr o = s.gpr o + BitVec.ofNat 64 512 ∧
      ∀ i < 256, Rep 8 (wordAt s'.mem (s.gpr o) i) (VG.Spec.MlKem.ntt F)[i]! := by
  refine WP.mono (ntt_passes (T := pW) (by decide) pF1_ok.1 pW_ok.1 pW_ok.2 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    (fun i => ⟨fun _ _ => rfl, fun j hj => by rw [Nat.blt_eq.mpr (show j < 8 from hj)]; rfl⟩) (by decide) hpo h9 hq (fun _ h => absurd h List.not_mem_nil) hp ho hs hF)
    fun s' ⟨l, g, h⟩ => ⟨l, g, ?_⟩
  have h := of_cells (T := pW) (t := .v 8 7) rfl (fun i => (i / 8, i % 8)) (fun i hi => ⟨by change i / 8 < 2; omega_using [hi], by
    change i % 8 < 8; omega_using [], by change 8 * (i / 8) + i % 8 = i; omega_using []⟩) h
  rw [ntt_eq_nttL]
  exact h

theorem nttInv_ok (h9 : s.gpr .r9 = s.syms yTbl) (hq : ∀ e < 16, wd s .xmm15 e = 3329#16) (hw : Covers [wR (s.gpr .rdi)] s.wr)
    (hF : ∀ i < 256, Rep 1 (wordAt s.mem (s.gpr .rdi) i) F[i]!) :
    WP isa Y.nttInv s fun s' => Left [] [.rax, .rdi] [wR (s.gpr .rdi)] s s' ∧ s'.gpr .rdi = s.gpr .rdi ∧
      ∀ i < 256, Rep 1 (wordAt s'.mem (s.gpr .rdi) i) (VG.Spec.MlKem.nttInv F)[i]! := by
  refine WP.seq (WP.mono (rows_set pI6.cs (by decide) (by decide) h9) fun s1 ⟨u1, c1⟩ => ?_)
  refine WP.seq (WP.mono (pass_ok (T := pI6) (Z.inv_ok F) pI6_ok.1 (s₀ := s1) (p := s.gpr .rdi) (o := s.gpr .rdi) (r := .rdi)
    (c := eight .rdi) (c' := eight .rdi) (ex := [.alu .add .rdi (.imm (BitVec.ofNat 32 256))]) (D := fun i => s.gpr .rdi + BitVec.ofNat 64 (256 * i))
    (by decide) (by decide) (by rw [u1.gpr]; exact (add_ofNat_zero _).symm)
    (fun i _ s3 h => by
      have := add_ok s3 .rdi (c := 256) (by decide)
      rwa [h, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_succ] at this)
    (fun i _ s3 _ h _ b hb => by rw [ea_eight h, Nat.blt_eq.mpr hb]; rfl)
    (fun i _ s3 _ h _ j hj => by rw [ea_eight h, Nat.blt_eq.mpr (show j < 8 from hj)]; rfl)
    (by rw [u1.gpr, u1.syms]; exact h9) (fun e he => by rw [u1.other _ (by decide) e he]; exact hq e he) c1
    (by rw [u1.rd, u1.wr]; exact hw.right) (by rw [u1.wr]; exact hw) (.inl ⟨rfl, pI6_ok.2⟩)
    fun i hi e he => by rw [u1.mem]; exact hF (16 * i + e) (by omega_using [hi, he])) fun s2 v2 => ?_)
  have L2 := v2.left
  refine WP.seq ((WP.block_append_iff (M := isa) (l₁ := ([.alu .sub .rdi (.imm (BitVec.ofNat 32 512))] : List Instr))).mpr
    (WP.mono (sub_ok s2 .rdi (by decide)) fun s3 o3 => ?_))
  have L3 := L2.one o3 (by decide)
  have g3 : s3.gpr .rdi = s.gpr .rdi := by rw [o3.val, v2.ptr]; exact BitVec.add_sub_cancel _ _
  have h3 : s3.gpr .r9 = s3.syms yTbl := by rw [L3.keep.gpr (by decide), L3.syms, u1.gpr, u1.syms]; exact h9
  refine WP.mono (rows_set pI1.cs (by decide) (by decide) h3) fun s4 ⟨u4, c4⟩ => ?_
  refine WP.mono (pass_ok (T := pI1) (Z.inv_ok F) pI1_ok.1 (s₀ := s4) (p := s.gpr .rdi) (o := s.gpr .rdi) (r := .rdi)
    (c := two .rdi) (c' := two .rdi) (ex := []) (D := fun _ => s.gpr .rdi) (by decide) (by decide) (by rw [u4.gpr, g3])
    (fun i _ s h => by
      have := empty_ok s .rdi
      rwa [h] at this)
    (fun i _ s _ h hr b _ => by rw [ea_two hr, h]; rfl) (fun i _ s _ h hr b _ => by rw [ea_two hr, h]; rfl)
    (by rw [u4.gpr, u4.syms]; exact h3) (fun e he => by rw [u4.other _ (by decide) e he]; exact L3.q e he) c4
    (by rw [u4.rd, u4.wr, L3.keep.2.1, L3.keep.2.2, u1.rd, u1.wr]; exact hw.right) (by rw [u4.wr, L3.keep.2.2, u1.wr]; exact hw)
    (.inl ⟨rfl, pI1_ok.2⟩) fun i hi e he => ?_) fun s5 v5 => ⟨?_, v5.ptr, fun i hi => ?_⟩
  · have := v2.done (i / 8) (by change _ < 2; omega_using [hi]) (i % 8) (by change _ < 8; omega_using []) e he
    rw [show pI6.oc (i / 8) (i % 8) = i by change 8 * (i / 8) + i % 8 = i; omega_using []] at this
    rw [u4.mem, o3.mem]; exact this
  · have L5 := v5.left
    exact {
      keep := (((show Keep [] s s1 from ⟨fun r _ => by rw [u1.gpr], u1.rd, u1.wr⟩).trans L3.keep).trans
        ((show Keep [] s3 s4 from ⟨fun r _ => by rw [u4.gpr], u4.rd, u4.wr⟩).trans L5.keep)).mono (by decide)
      syms := L5.syms.trans (u4.syms.trans (L3.syms.trans u1.syms))
      q := L5.q
      cs := fun _ h => absurd h List.not_mem_nil
      frame := by
        have f3 := L3.frame
        have f5 := L5.frame
        rw [u1.mem] at f3
        rw [u4.mem] at f5
        exact f3.trans f5 }
  · have := of_cells (T := pI1) (t := .m 129) rfl (fun i => (i % 8, i / 8)) (fun i hi => ⟨by change i % 8 < 8; omega_using [], by
      change i / 8 < 2; omega_using [hi], by change i % 8 + 8 * (i / 8) = i; omega_using []⟩) v5.done i hi
    rw [nttInv_eq_nttInvL, Z.map_mul_get _ _ hi, ← Z.κ_inv]
    exact this

end

open Z (Acc sumD sumD_rep madd_rep lin1 lin2)

/-! ## The doublewords -/

/-- Doubleword `j` of a register. -/
def dd (s : State) (r : XReg) (j : Nat) : BitVec 32 := dword (s.lane r (j / 4)) (j % 4)

theorem wd_dd (s : State) (r : XReg) (e : Nat) : wd s r e = (dd s r (e / 2)).extractLsb' (16 * (e % 2)) 16 := by
  rw [wd, dd, word_eq_dword _ (mod8_lt e), show e / 2 / 4 = e / 8 by omega_using [], show e / 2 % 4 = e % 8 / 2 by omega_using [],
    show e % 8 % 2 = e % 2 by omega_using []]

theorem dd_toNat (s : State) (r : XReg) (j : Nat) : (dd s r j).toNat = (wd s r (2 * j)).toNat + 65536 * (wd s r (2 * j + 1)).toNat := by
  rw [wd_dd s r (2 * j), wd_dd s r (2 * j + 1), show 2 * j / 2 = j by omega_using [], show (2 * j + 1) / 2 = j by omega_using [],
    show 2 * j % 2 = 0 by omega_using [], show (2 * j + 1) % 2 = 1 by omega_using []]
  have := (dd s r j).isLt
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.mul_zero, Nat.mul_one, Nat.pow_zero, Nat.div_one]
  omega_using [this]

theorem Same.dd {ds : List XReg} {s s' : State} (h : Same ds s s') {r : XReg} (hr : r ∉ ds) {j : Nat} (hj : j < 8) : Y.dd s' r j = Y.dd s r j :=
  BitVec.eq_of_toNat_eq (by rw [dd_toNat, dd_toNat, h.other r hr _ (by omega_using [hj]), h.other r hr _ (by omega_using [hj])])

/-- `s'` is `s` with the doublewords of `d` set to `v 0` to `v 7`. -/
structure DUpd (s s' : State) (d : XReg) (v : Nat → BitVec 32) : Prop where
  val : ∀ j < 8, dd s' d j = v j
  same : Same [d] s s'

theorem wp_dop {o : VOp} {is : List Instr} {s : State} {Q : State → Prop} {d : XReg} {v : Nat → BitVec 32}
    (h : DUpd s (o.exec s) d v) (k : ∀ s', DUpd s s' d v → WP isa (.block is) s' Q) : WP isa (.block (.vop o :: is)) s Q :=
  WP.block_cons_iff.mpr ⟨_, by simp only [exec], k _ h⟩

theorem DUpd.setV (s : State) (d : XReg) (f : Nat → BitVec 128) {v : Nat → BitVec 32} (hf : ∀ j < 8, dword (f (j / 4)) (j % 4) = v j) :
    DUpd s (s.setV .l256 d (f 0) (f 1)) d v :=
  ⟨fun j hj => by
    rw [← hf j hj, dd]
    rcases (by omega_using [hj] : j / 4 = 0 ∨ j / 4 = 1) with h | h <;> rw [h]
    · exact congrArg (dword · _) (show (s.setV .l256 d (f 0) (f 1)).lane d 0 = f 0 by rw [State.lane_setV256, ifp rfl]; rfl)
    · exact congrArg (dword · _) (show (s.setV .l256 d (f 0) (f 1)).lane d 1 = f 1 by rw [State.lane_setV256, ifp rfl]; rfl), (WUpd.setV s d f).same⟩

theorem dupd_bin (op : VBinOp) {v : Nat → BitVec 32} (s : State) (d a b : XReg)
    (hf : ∀ j < 8, dword (op.sse.eval (s.lane a (j / 4)) (s.lane b (j / 4))) (j % 4) = v j) :
    DUpd s ((VOp.vbin op .l256 d a b).exec s) d v := DUpd.setV s d (fun l => op.sse.eval (s.lane a l) (s.lane b l)) hf

theorem dupd_add (s : State) (d a b : XReg) : DUpd s ((VOp.vbin .vpaddd .l256 d a b).exec s) d fun j => dd s a j + dd s b j :=
  dupd_bin .vpaddd s d a b fun _ _ => dword_paddd _ _ (Nat.mod_lt _ (by decide))

theorem dupd_sub (s : State) (d a b : XReg) : DUpd s ((VOp.vbin .vpsubd .l256 d a b).exec s) d fun j => dd s a j - dd s b j :=
  dupd_bin .vpsubd s d a b fun _ _ => dword_psubd _ _ (Nat.mod_lt _ (by decide))

theorem dupd_srl (s : State) (d a : XReg) (n : BitVec 8) (hn : n.toNat < 32) :
    DUpd s ((VOp.vshift .psrld .l256 d a n).exec s) d fun j => dd s a j >>> n.toNat :=
  DUpd.setV s d (fun l => XShiftOp.psrld.eval (s.lane a l) n) fun _ _ => dword_psrld _ _ hn (Nat.mod_lt _ (by decide))

theorem dupd_madd (s : State) (d a b : XReg) : DUpd s ((VOp.vbin .vpmaddwd .l256 d a b).exec s) d fun j =>
    mulWordsSigned (wd s a (2 * j)) (wd s b (2 * j)) + mulWordsSigned (wd s a (2 * j + 1)) (wd s b (2 * j + 1)) :=
  dupd_bin .vpmaddwd s d a b fun j _ => by
    simp only [wd, show 2 * j / 8 = j / 4 by omega_using [], show (2 * j + 1) / 8 = j / 4 by omega_using [],
      show 2 * j % 8 = 2 * (j % 4) by omega_using [], show (2 * j + 1) % 8 = 2 * (j % 4) + 1 by omega_using []]
    exact dword_pmaddwd _ _ (Nat.mod_lt _ (by decide))

/-! ## Operations with memory -/

theorem load_word (m : Mem) (a : Addr) {l i : Nat} (hl : l < 2) (hi : i < 8) :
    word ((m.readW a 256).extractLsb' (128 * l) 128) i = wordAt m a (8 * l + i) := by
  have := readW_extract (k := 2 * (8 * l + i)) (n := 2) m a (w := 256) (by omega_using [hl, hi])
  rw [show 8 * (2 * (8 * l + i)) = 16 * (8 * l + i) by omega_using []] at this
  rw [wordAt, wAddr, ← this, ← NttR.word_split _ (by omega_using [hl, hi]), show (8 * l + i) / 8 = l by omega_using [hi],
    show (8 * l + i) % 8 = i by omega_using [hi]]
  rcases (by omega_using [hl] : l = 0 ∨ l = 1) with h | h <;> rw [h] <;> rfl

theorem wp_vload {op : VBinOp} {d a : XReg} {m : MemOp} {is : List Instr} {s : State} {Q : State → Prop}
    (h : InRegions (s.rd ++ s.wr) (s.ea m) 32)
    (k : WP isa (.block is) (s.setV .l256 d (op.sse.eval (s.lane a 0) ((s.mem.readW (s.ea m) 256).extractLsb' (128 * 0) 128))
      (op.sse.eval (s.lane a 1) ((s.mem.readW (s.ea m) 256).extractLsb' (128 * 1) 128))) Q) :
    WP isa (.block (.vbinLoad op .l256 d a m :: is)) s Q :=
  WP.block_cons_iff.mpr ⟨_, by simp only [exec, State.load256]; rw [ifp h]; rfl, k⟩

theorem wp_maddm {d a : XReg} {m : MemOp} {is : List Instr} {s : State} {Q : State → Prop} (h : InRegions (s.rd ++ s.wr) (s.ea m) 32)
    (k : ∀ s', DUpd s s' d (fun j => mulWordsSigned (wd s a (2 * j)) (wordAt s.mem (s.ea m) (2 * j)) +
      mulWordsSigned (wd s a (2 * j + 1)) (wordAt s.mem (s.ea m) (2 * j + 1))) → WP isa (.block is) s' Q) :
    WP isa (.block (.vbinLoad .vpmaddwd .l256 d a m :: is)) s Q :=
  wp_vload h (k _ (DUpd.setV s d (fun l => XBinOp.pmaddwd.eval (s.lane a l) ((s.mem.readW (s.ea m) 256).extractLsb' (128 * l) 128)) fun j hj => by
    rw [dword_pmaddwd _ _ (Nat.mod_lt _ (by decide)), load_word _ _ (by omega_using [hj]) (by omega_using []),
      load_word _ _ (by omega_using [hj]) (by omega_using []), wd_lane _ _ (by omega_using []), wd_lane _ _ (by omega_using []),
      show 8 * (j / 4) + 2 * (j % 4) = 2 * j by omega_using [], show 8 * (j / 4) + (2 * (j % 4) + 1) = 2 * j + 1 by omega_using []]))

theorem wp_addm {d a : XReg} {m : MemOp} {is : List Instr} {s : State} {Q : State → Prop} (h : InRegions (s.rd ++ s.wr) (s.ea m) 32)
    (k : ∀ s', WUpd s s' d (fun e => wd s a e + wordAt s.mem (s.ea m) e) → WP isa (.block is) s' Q) :
    WP isa (.block (.vbinLoad .vpaddw .l256 d a m :: is)) s Q :=
  wp_vload h (k _ ((WUpd.setV s d fun l => XBinOp.paddw.eval (s.lane a l) ((s.mem.readW (s.ea m) 256).extractLsb' (128 * l) 128)).congr
    fun e he => by
      rw [word_paddw _ _ (mod8_lt e), load_word _ _ (by omega_using [he]) (mod8_lt e), show 8 * (e / 8) + e % 8 = e by omega_using []]; rfl))

/-! ## A term -/

/-- The sums in `xmm3` and `xmm4`. -/
def Sums (b : Nat) (s : State) (u v : Nat → Zq) : Prop := ∀ d < 8, RepD b (dd s .xmm3 d) (κ 131 * u d) ∧ RepD b (dd s .xmm4 d) (κ 131 * v d)

theorem term_ok {g : Reg} {o b : Nat} {first : Bool} {s : State} {x0 x1 y0 y1 z1 u v : Nat → Zq}
    (hA : InRegions (s.rd ++ s.wr) (s.ea (ax g o)) 32) (hB : InRegions (s.rd ++ s.wr) (s.ea (ax g (o + 512))) 32)
    (hx : ∀ d < 8, Near (wd s .xmm0 (2 * d)) (x0 d) ∧ Near (wd s .xmm0 (2 * d + 1)) (x1 d))
    (ha : ∀ d < 8, Rep 1 (wordAt s.mem (s.ea (ax g o)) (2 * d)) (κ 131 * y0 d) ∧
      Rep 1 (wordAt s.mem (s.ea (ax g o)) (2 * d + 1)) (κ 131 * z1 d))
    (hb : ∀ d < 8, Rep 1 (wordAt s.mem (s.ea (ax g (o + 512))) (2 * d)) (κ 131 * y1 d) ∧
      Rep 1 (wordAt s.mem (s.ea (ax g (o + 512))) (2 * d + 1)) (κ 131 * y0 d))
    (hb6 : b ≤ 6) (hs : bif first then b = 0 ∧ ∀ d < 8, u d = 0 ∧ v d = 0 else Sums b s u v) :
    WP isa (.block (term g o first)) s fun s' => Same [.xmm1, .xmm2, .xmm3, .xmm4] s s' ∧
      Sums (b + 2) s' (fun d => u d + (x0 d * y0 d + x1 d * z1 d)) fun d => v d + (x0 d * y1 d + x1 d * y0 d) := by
  have hp : ∀ d < 8, RepD 2 (mulWordsSigned (wd s .xmm0 (2 * d)) (wordAt s.mem (s.ea (ax g o)) (2 * d)) +
        mulWordsSigned (wd s .xmm0 (2 * d + 1)) (wordAt s.mem (s.ea (ax g o)) (2 * d + 1))) (κ 131 * (x0 d * y0 d + x1 d * z1 d)) ∧
      RepD 2 (mulWordsSigned (wd s .xmm0 (2 * d)) (wordAt s.mem (s.ea (ax g (o + 512))) (2 * d)) +
        mulWordsSigned (wd s .xmm0 (2 * d + 1)) (wordAt s.mem (s.ea (ax g (o + 512))) (2 * d + 1))) (κ 131 * (x0 d * y1 d + x1 d * y0 d)) :=
    fun d hd => by
      rw [← lin2, ← lin2]
      exact ⟨madd_rep (hx d hd).1 (hx d hd).2 (ha d hd).1 (ha d hd).2, madd_rep (hx d hd).1 (hx d hd).2 (hb d hd).1 (hb d hd).2⟩
  have key : ∀ (r r' : XReg), r ≠ .xmm0 → r' ≠ r → ∀ {is : List Instr} {Q : State → Prop},
      (∀ s2, Same [r, r'] s s2 → (∀ d < 8, RepD 2 (dd s2 r d) (κ 131 * (x0 d * y0 d + x1 d * z1 d)) ∧
        RepD 2 (dd s2 r' d) (κ 131 * (x0 d * y1 d + x1 d * y0 d))) → WP isa (.block is) s2 Q) →
      WP isa (.block (.vbinLoad .vpmaddwd .l256 r .xmm0 (ax g o) :: .vbinLoad .vpmaddwd .l256 r' .xmm0 (ax g (o + 512)) :: is)) s Q :=
    fun r r' h0 hr is Q k => wp_maddm hA fun s1 u1 => by
      have e1 : s1.ea (ax g (o + 512)) = s.ea (ax g (o + 512)) := by simp only [State.ea, ax, u1.same.gpr]
      refine wp_maddm (by rw [e1, u1.same.rd, u1.same.wr]; exact hB) fun s2 u2 => k s2 (u1.same.trans u2.same) fun d hd => ?_
      rw [u2.same.dd (by simpa using hr.symm) hd, u1.val d hd, u2.val d hd, e1, u1.same.mem,
        u1.same.other .xmm0 (by simpa using h0.symm) _ (by omega_using [hd]), u1.same.other .xmm0 (by simpa using h0.symm) _ (by omega_using [hd])]
      exact hp d hd
  cases first with
  | true =>
    refine key .xmm3 .xmm4 (by decide) (by decide) fun s2 h2 v2 => WP.block_nil ⟨h2.mono (by simp), fun d hd => ?_⟩
    obtain ⟨rfl, hs⟩ := hs
    simp only [(hs d hd).1, (hs d hd).2, Fin.zero_add]
    exact v2 d hd
  | false =>
    refine key .xmm1 .xmm2 (by decide) (by decide) fun s4 h4 v4 =>
      wp_dop (dupd_add s4 .xmm3 .xmm3 .xmm1) fun s5 u5 => wp_dop (dupd_add s5 .xmm4 .xmm4 .xmm2) fun s6 u6 => WP.block_nil ?_
    refine ⟨((h4.trans u5.same).trans u6.same).mono (by simp), fun d hd => ?_⟩
    rw [u6.same.dd (by decide) hd, u5.val d hd, u6.val d hd, u5.same.dd (by decide) hd, u5.same.dd (by decide) hd,
      h4.dd (r := .xmm3) (by decide) hd, h4.dd (r := .xmm4) (by decide) hd, ← lin1 _ (u d), ← lin1 _ (v d)]
    exact ⟨(hs d hd).1.add (v4 d hd).1 (by omega_using [hb6]), (hs d hd).2.add (v4 d hd).2 (by omega_using [hb6])⟩

/-- The constants of `sums`. -/
abbrev tCs : List (XReg × Nat) := [(.xmm13, 197), (.xmm14, 198)]

theorem t_rows : (∀ e < 16, rowW 197 e = W.qinvW) ∧ ∀ d < 8, rowW 198 (2 * d) = W.qW ∧ rowW 198 (2 * d + 1) = 0 := by decide +kernel

theorem sums_ok {b : Nat} {s : State} {u v : Nat → Zq} (hc : Consts tCs s) (hb : b ≤ 8) (hs : Sums b s u v) :
    WP isa (.block sums) s fun s' => Same [.xmm0, .xmm1, .xmm2, .xmm3, .xmm4] s s' ∧
      ∀ d < 8, Rep 1 (wd s' .xmm0 (2 * d)) (u d) ∧ Rep 1 (wd s' .xmm0 (2 * d + 1)) (v d) := by
  refine wp_vop (upd_mullw s .xmm1 .xmm3 .xmm13) fun s1 u1 => wp_vop (upd_mullw s1 .xmm2 .xmm4 .xmm13) fun s2 u2 =>
    wp_dop (dupd_madd s2 .xmm1 .xmm1 .xmm14) fun s3 u3 => wp_dop (dupd_madd s3 .xmm2 .xmm2 .xmm14) fun s4 u4 =>
    wp_dop (dupd_sub s4 .xmm3 .xmm3 .xmm1) fun s5 u5 => wp_dop (dupd_sub s5 .xmm4 .xmm4 .xmm2) fun s6 u6 =>
    wp_dop (dupd_srl s6 .xmm3 .xmm3 16 (by decide)) fun s7 u7 => wp_vop (upd_blendw s7 .xmm0 .xmm3 .xmm4 0xAA) fun s8 u8 => WP.block_nil ?_
  refine ⟨(((((((u1.same.trans u2.same).trans u3.same).trans u4.same).trans u5.same).trans u6.same).trans u7.same).trans u8.same).mono (by simp),
    fun d hd => ?_⟩
  have h0 : 2 * d < 16 := by omega_using [hd]
  have h1 : 2 * d + 1 < 16 := by omega_using [hd]
  have c13 : ∀ e < 16, wd s .xmm13 e = W.qinvW := fun e he => (hc (.xmm13, 197) (by simp) e he).trans (t_rows.1 e he)
  have c14 : wd s .xmm14 (2 * d) = W.qW ∧ wd s .xmm14 (2 * d + 1) = 0 :=
    ⟨(hc (.xmm14, 198) (by simp) _ h0).trans (t_rows.2 d hd).1, (hc (.xmm14, 198) (by simp) _ h1).trans (t_rows.2 d hd).2⟩
  have w : ∀ r, (dd s r d).extractLsb' 0 16 = wd s r (2 * d) := fun r => by
    rw [wd_dd, show 2 * d / 2 = d by omega_using [], show 2 * d % 2 = 0 by omega_using []]
  have d3 : dd s6 .xmm3 d = sumD (dd s .xmm3 d) := by
    rw [u6.same.dd (by decide) hd, u5.val d hd, u4.same.dd (by decide) hd, u3.same.dd (by decide) hd, u2.same.dd (by decide) hd,
      u1.same.dd (by decide) hd, u4.same.dd (by decide) hd, u3.val d hd, u2.other _ (by decide) _ h0, u2.other _ (by decide) _ h0,
      u2.other _ (by decide) _ h1, u2.other _ (by decide) _ h1, u1.other .xmm14 (by decide) _ h0, u1.other .xmm14 (by decide) _ h1,
      c14.1, c14.2, mulWordsSigned_zero, u1.val _ h0, c13 _ h0, sumD, w]
    exact congrArg _ (BitVec.add_zero _)
  have d4 : dd s6 .xmm4 d = sumD (dd s .xmm4 d) := by
    rw [u6.val d hd, u5.same.dd (by decide) hd, u5.same.dd (by decide) hd, u4.same.dd (by decide) hd, u3.same.dd (by decide) hd,
      u2.same.dd (by decide) hd, u1.same.dd (by decide) hd, u4.val d hd, u3.same.other _ (by decide) _ h0, u3.same.other _ (by decide) _ h0,
      u3.same.other _ (by decide) _ h1, u3.same.other _ (by decide) _ h1, u2.other .xmm14 (by decide) _ h0, u2.other .xmm14 (by decide) _ h1,
      u1.other .xmm14 (by decide) _ h0, u1.other .xmm14 (by decide) _ h1, c14.1, c14.2, mulWordsSigned_zero,
      u2.val _ h0, u1.other .xmm4 (by decide) _ h0, u1.other .xmm13 (by decide) _ h0, c13 _ h0, sumD, w]
    exact congrArg _ (BitVec.add_zero _)
  have b0 : ∀ d < 8, (0xAA : BitVec 8).getLsbD (2 * d % 8) = false ∧ (0xAA : BitVec 8).getLsbD ((2 * d + 1) % 8) = true := by decide
  rw [u8.val _ h0, u8.val _ h1, (b0 d hd).1, (b0 d hd).2]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  rw [wd_dd s7 .xmm3, wd_dd s7 .xmm4, show 2 * d / 2 = d by omega_using [], show (2 * d + 1) / 2 = d by omega_using [],
    show 2 * d % 2 = 0 by omega_using [], show (2 * d + 1) % 2 = 1 by omega_using [], u7.val d hd, u7.same.dd (by decide) hd, d3, d4]
  have sh : ∀ x : BitVec 32, (x >>> (16 : BitVec 8).toNat).extractLsb' (16 * 0) 16 = x.extractLsb' 16 16 := fun x => by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight, show (16 : BitVec 8).toNat = 16 from rfl, Nat.mul_zero, Nat.shiftRight_zero]
  rw [sh]
  exact ⟨sumD_rep (hs d hd).1 hb, sumD_rep (hs d hd).2 hb⟩

/-! ## The terms of a row -/

theorem acc_get {f g acc : Nat → Poly} {k n b d : Nat} (hA : Acc f g acc k) (hn : n < k) (hb : b < 16) (hd : d < 8) :
    (acc (n + 1))[16 * b + 2 * d]! = (acc n)[16 * b + 2 * d]! + ((f n)[16 * b + 2 * d]! * (g n)[16 * b + 2 * d]! +
      (f n)[16 * b + 2 * d + 1]! * (gamma (8 * b + d) * (g n)[16 * b + 2 * d + 1]!)) ∧
    (acc (n + 1))[16 * b + 2 * d + 1]! = (acc n)[16 * b + 2 * d + 1]! + ((f n)[16 * b + 2 * d]! * (g n)[16 * b + 2 * d + 1]! +
      (f n)[16 * b + 2 * d + 1]! * (g n)[16 * b + 2 * d]!) := by
  have h := hA.get hn (b := b / 2) (d := 8 * (b % 2) + d) (by omega_using [hb]) (by omega_using [hd])
  rwa [show 32 * (b / 2) + 2 * (8 * (b % 2) + d) = 16 * b + 2 * d by omega_using [],
    show 16 * (b / 2) + (8 * (b % 2) + d) = 8 * b + d by omega_using []] at h

abbrev tmps : List XReg := [.xmm0, .xmm1, .xmm2, .xmm3, .xmm4]

/-- `ld` puts register `b` of `f` in `xmm0`. -/
def LdOk (ld : List Instr) (f : Poly) (b : Nat) (s : State) : Prop := ∀ s1, Same tmps s s1 →
  WP isa (.block ld) s1 fun s2 => Same [.xmm0, .xmm1, .xmm2] s1 s2 ∧ ∀ e < 16, Near (wd s2 .xmm0 e) f[16 * b + e]!

theorem fac_get {m : Mem} {p : Addr} {G : Poly} (hG : Fac m p G) {b d : Nat} (hb : b < 16) (hd : d < 8) :
    (Rep 1 (wordAt m p (16 * b + 2 * d)) (κ 131 * G[16 * b + 2 * d]!) ∧
      Rep 1 (wordAt m p (16 * b + (2 * d + 1))) (κ 131 * (gamma (8 * b + d) * G[16 * b + 2 * d + 1]!))) ∧
    Rep 1 (wordAt m p (256 + 16 * b + 2 * d)) (κ 131 * G[16 * b + 2 * d + 1]!) ∧
      Rep 1 (wordAt m p (256 + 16 * b + (2 * d + 1))) (κ 131 * G[16 * b + 2 * d]!) := by
  have a := Z.fac_a hG (b := b / 2) (d := 8 * (b % 2) + d) (by omega_using [hb]) (by omega_using [hd])
  have c := Z.fac_b hG (b := b / 2) (d := 8 * (b % 2) + d) (by omega_using [hb]) (by omega_using [hd])
  rw [show 32 * (b / 2) + 2 * (8 * (b % 2) + d) = 16 * b + 2 * d by omega_using [],
    show 32 * (b / 2) + (2 * (8 * (b % 2) + d) + 1) = 16 * b + (2 * d + 1) by omega_using [],
    show 16 * (b / 2) + (8 * (b % 2) + d) = 8 * b + d by omega_using []] at a
  rw [show 32 * (b / 2) + 2 * (8 * (b % 2) + d) = 16 * b + 2 * d by omega_using [],
    show 256 + 32 * (b / 2) + 2 * (8 * (b % 2) + d) = 256 + 16 * b + 2 * d by omega_using [],
    show 256 + 32 * (b / 2) + (2 * (8 * (b % 2) + d) + 1) = 256 + 16 * b + (2 * d + 1) by omega_using []] at c
  exact ⟨a, c⟩

theorem terms_ok {ld : Nat → List Instr} {f g acc : Nat → Poly} {k b : Nat} (hk : k ≤ 4) (hb : b < 16) (hA : Acc f g acc k) {s : State}
    (hr : s.gpr .rax = BitVec.ofNat 64 (32 * 1 * b)) (hg : ∀ j < k, Fac s.mem (s.gpr .r8 + BitVec.ofNat 64 (1024 * j)) (g j))
    (hc : Covers [⟨s.gpr .r8, 1024 * k⟩] (s.rd ++ s.wr)) (hl : ∀ j < k, LdOk (ld j) (f j) b s) : ∀ {n : Nat}, n ≤ k →
    WP isa (.block (terms ld n)) s fun s' => Same tmps s s' ∧
      (n ≠ 0 → Sums (2 * n) s' (fun d => (acc n)[16 * b + 2 * d]!) fun d => (acc n)[16 * b + 2 * d + 1]!)
  | 0, _ => WP.block_nil ⟨Same.refl _ _, fun h => absurd rfl h⟩
  | n + 1, hn => by
    rw [terms, List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono (terms_ok hk hb hA hr hg hc hl (Nat.le_of_succ_le hn)) fun s1 ⟨h1, v1⟩ => ?_
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, WP.block_append_iff]
    refine WP.mono (hl n hn s1 h1) fun s2 ⟨h2, v2⟩ => ?_
    have h12 : Same tmps s s2 := (h1.trans h2).mono (by decide)
    have hr2 : s2.gpr .rax = BitVec.ofNat 64 (32 * 1 * b) := by rw [h12.gpr]; exact hr
    have eA : s2.ea (ax .r8 (1024 * n)) = s.gpr .r8 + BitVec.ofNat 64 (1024 * n) + BitVec.ofNat 64 (2 * (16 * b)) := by
      rw [ea_ax _ _ hr2, h12.gpr, BitVec.add_assoc, ← BitVec.ofNat_add, show 2 * (16 * b) = 32 * 1 * b by omega_using []]
    have eB : s2.ea (ax .r8 (1024 * n + 512)) = s.gpr .r8 + BitVec.ofNat 64 (1024 * n) + BitVec.ofNat 64 (2 * (256 + 16 * b)) := by
      rw [ea_ax _ _ hr2, h12.gpr, BitVec.add_assoc, ← BitVec.ofNat_add, show 1024 * n + 512 + 32 * 1 * b = 1024 * n + 2 * (256 + 16 * b) by omega_using []]
    have hin : ∀ o, o ≤ 496 → InRegions (s2.rd ++ s2.wr) (s.gpr .r8 + BitVec.ofNat 64 (1024 * n) + BitVec.ofNat 64 (2 * o)) 32 := fun o ho => by
      rw [h12.rd, h12.wr, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hc _ _ ⟨_, List.mem_singleton_self _, Offset.contains_base _ (by omega_using [hn, ho]) (by omega_using [hn, hk, ho])⟩
    have hG := hg n hn
    refine WP.mono (term_ok (b := 2 * n) (u := fun d => (acc n)[16 * b + 2 * d]!) (v := fun d => (acc n)[16 * b + 2 * d + 1]!)
      (x0 := fun d => (f n)[16 * b + 2 * d]!) (x1 := fun d => (f n)[16 * b + 2 * d + 1]!)
      (y0 := fun d => (g n)[16 * b + 2 * d]!) (y1 := fun d => (g n)[16 * b + 2 * d + 1]!)
      (z1 := fun d => gamma (8 * b + d) * (g n)[16 * b + 2 * d + 1]!)
      (by rw [eA]; exact hin _ (by omega_using [hb])) (by rw [eB]; exact hin _ (by omega_using [hb]))
      (fun d hd => ⟨v2 _ (by omega_using [hd]), v2 _ (by omega_using [hd])⟩) (fun d hd => ?_) (fun d hd => ?_) (by omega_using [hn, hk]) ?_)
      fun s3 ⟨h3, v3⟩ => ⟨(h12.trans h3).mono (by decide), fun _ d hd => ?_⟩
    · rw [eA, h12.mem, Z.wordAt_off, Z.wordAt_off]; exact (fac_get hG hb hd).1
    · rw [eB, h12.mem, Z.wordAt_off, Z.wordAt_off]; exact (fac_get hG hb hd).2
    · by_cases h0 : n = 0
      · subst h0
        refine ⟨rfl, fun d hd => ?_⟩
        rw [hA.zero]
        exact ⟨zero_get (by rw [n_eq]; omega_using [hb, hd]), zero_get (by rw [n_eq]; omega_using [hb, hd])⟩
      · rw [beq_false_of_ne h0]
        intro d hd
        rw [h2.dd (by decide) hd, h2.dd (by decide) hd]
        exact v1 h0 d hd
    · have a0 := acc_get hA hn hb hd
      change RepD _ _ (κ 131 * (acc (n + 1))[16 * b + 2 * d]!) ∧ RepD _ _ (κ 131 * (acc (n + 1))[16 * b + 2 * d + 1]!)
      rw [a0.1, a0.2]
      exact v3 d hd

/-- 16 coefficients of a row, in `xmm0`. -/
theorem rowW_ok {ld : Nat → List Instr} {f g acc : Nat → Poly} {k b : Nat} (hk : k ≤ 4) (hk0 : k ≠ 0) (hb : b < 16) (hA : Acc f g acc k)
    {s : State} (hr : s.gpr .rax = BitVec.ofNat 64 (32 * 1 * b)) (hg : ∀ j < k, Fac s.mem (s.gpr .r8 + BitVec.ofNat 64 (1024 * j)) (g j))
    (hc : Covers [⟨s.gpr .r8, 1024 * k⟩] (s.rd ++ s.wr)) (hl : ∀ j < k, LdOk (ld j) (f j) b s) (hcs : Consts tCs s) :
    WP isa (.block (terms ld k ++ sums)) s fun s' => Same tmps s s' ∧ ∀ e < 16, Rep 1 (wd s' .xmm0 e) (acc k)[16 * b + e]! := by
  refine WP.block_append_iff.mpr (WP.mono (terms_ok hk hb hA hr hg hc hl (Nat.le_refl k)) fun s1 ⟨h1, v1⟩ => ?_)
  refine WP.mono (sums_ok (hcs.same h1 (by decide)) (by omega_using [hk]) (v1 hk0)) fun s2 ⟨h2, v2⟩ =>
    ⟨(h1.trans h2).mono (by decide), fun e he => ?_⟩
  have w := v2 (e / 2) (by omega_using [he])
  rcases (by omega_using [] : e % 2 = 0 ∨ e % 2 = 1) with h' | h'
  · have w := w.1
    rwa [show 2 * (e / 2) = e by omega_using [h']] at w
  · have w := w.2
    rwa [show 2 * (e / 2) + 1 = e by omega_using [h'], show 16 * b + 2 * (e / 2) + 1 = 16 * b + e by omega_using [h']] at w

/-! ## A row -/

/-- After `i` registers of the row `S` at `rdi`, from `s₀`; `rdx` is `D i`. -/
structure RInv (s₀ : State) (D : Nat → Addr) (S : Poly) (i : Nat) (s : State) : Prop where
  keep : Keep [.rax, .rdx] s₀ s
  syms : s.syms = s₀.syms
  rdx : s.gpr .rdx = D i
  vec : ∀ r, r ∉ tmps → ∀ e < 16, wd s r e = wd s₀ r e
  frame : Frame [wR (s₀.gpr .rdi)] s₀.mem s.mem
  done : ∀ j < 16 * i, Rep 1 (wordAt s.mem (s₀.gpr .rdi) j) S[j]!

/-- The words of a polynomial at `p` after a store to its cell `i`. -/
theorem wordAt_cell (m : Mem) (p : Addr) (s : State) (r : XReg) {i j : Nat} (hi : i < 16) (hj : j < 256) :
    wordAt (m.writeW (cell p i) (s.ymm r)) p j = if j / 16 = i then wd s r (j % 16) else wordAt m p j := by
  have hj' : 16 * (j / 16) + j % 16 = j := by omega_using []
  split
  · rename_i h
    rw [← hj', ← cell_word, h, wordAt_yst _ _ _ _ (by omega_using []), show (16 * i + j % 16) % 16 = j % 16 by omega_using []]
  · rename_i h
    have hf : Frame [⟨cell p i, 32⟩] m (m.writeW (cell p i) (s.ymm r)) :=
      (Frame.refl [⟨cell p i, 32⟩] m).writeW (w := 256) (List.mem_singleton_self _) (s.ymm r) (Region.contains_self _ _)
    conv => lhs; rw [← hj', ← cell_word]
    rw [word_keep hf (fun R hR => ?_) (by omega_using []), cell_word, hj']
    rw [List.mem_singleton.mp hR]
    exact Offset.disjoint _ (by omega_using [h]) (by omega_using [hj]) (by omega_using [hi])

theorem rowLoop_ok {ld : Nat → List Instr} {ex : List Instr} {f g acc : Nat → Poly} {D : Nat → Addr} {k : Nat} (hk : k ≤ 4) (hk0 : k ≠ 0)
    (hA : Acc f g acc k) {s₀ : State} (hD : s₀.gpr .rdx = D 0) (hcs : Consts tCs s₀)
    (hg : ∀ j < k, Fac s₀.mem (s₀.gpr .r8 + BitVec.ofNat 64 (1024 * j)) (g j))
    (hgd : ∀ j < k, (pR (s₀.gpr .r8 + BitVec.ofNat 64 (1024 * j))).Disjoint (wR (s₀.gpr .rdi)))
    (hgc : Covers [⟨s₀.gpr .r8, 1024 * k⟩] (s₀.rd ++ s₀.wr)) (hw : Covers [wR (s₀.gpr .rdi)] s₀.wr)
    (hl : ∀ i < 16, ∀ s, RInv s₀ D (acc k) i s → s.gpr .rax = BitVec.ofNat 64 (32 * 1 * i) → ∀ j < k, LdOk (ld j) (f j) i s)
    (hex : ∀ i < 16, ∀ s, s.gpr .rdx = D i → WP isa (.block ex) s fun s' => One .rdx (D (i + 1)) s s') :
    WP isa (axLoop 32 16 (terms ld k ++ sums ++ ([yst (ax .rdi 0) .xmm0] ++ ex))) s₀ (RInv s₀ D (acc k) 16) := by
  refine axLoop_ok (by decide) (by decide) (by decide) (RInv s₀ D (acc k)) (fun i v s s' o h => {
      keep := (h.keep.trans o.keep).mono (by simp)
      syms := o.syms.trans h.syms
      rdx := by rw [o.keep.gpr (by decide)]; exact h.rdx
      vec := fun r hr e he => (One.wd o r e he).trans (h.vec r hr e he)
      frame := by rw [o.mem]; exact h.frame
      done := by rw [o.mem]; exact h.done }) (fun i hi s h hr => ?_)
    ⟨Keep.refl _ _, rfl, hD, fun _ _ _ _ => rfl, Frame.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have g8 : s.gpr .r8 = s₀.gpr .r8 := h.keep.gpr (by decide)
  have gdi : s.gpr .rdi = s₀.gpr .rdi := h.keep.gpr (by decide)
  have hr' : s.gpr .rax = BitVec.ofNat 64 (32 * 1 * i) := hr
  refine WP.block_append_iff.mpr (WP.mono (rowW_ok hk hk0 hi hA hr' (fun j hj => by
    rw [g8]; exact (hg j hj).frame h.frame fun r hr => by rw [List.mem_singleton.mp hr]; exact hgd j hj)
    (by rw [g8, h.keep.2.1, h.keep.2.2]; exact hgc) (hl i hi s h hr') fun p hp e he => (h.vec p.1 (by
      have : ∀ p ∈ tCs, p.1 ∉ tmps := by decide
      exact this p hp) e he).trans (hcs p hp e he)) fun s1 ⟨h1, v1⟩ => WP.block_append_iff.mpr ?_)
  have ea1 : s1.ea (ax .rdi 0) = cell (s₀.gpr .rdi) i := by
    rw [ea_ax s1 .rdi (w := 1) (i := i) (by rw [h1.gpr]; exact hr'), h1.gpr, gdi, Nat.zero_add]
  have hin : (wR (s₀.gpr .rdi)).Contains (cell (s₀.gpr .rdi) i) 32 := Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])
  refine WP.mono (yst_ok (by rw [ea1, h1.wr, h.keep.2.2]; exact hw _ _ ⟨_, List.mem_singleton_self _, hin⟩)) fun s2 e2 => ?_
  rw [ea1, h1.mem] at e2
  have z2 : ∀ r e, wd s2 r e = wd s1 r e := fun r e => by rw [e2]; rfl
  have g2 : s2.gpr = s.gpr := by rw [e2]; exact h1.gpr
  have m2 : s2.mem = s.mem.writeW (cell (s₀.gpr .rdi) i) (s1.ymm .xmm0) := by rw [e2]
  have k2 : s2.rd = s.rd ∧ s2.wr = s.wr ∧ s2.syms = s.syms := by rw [e2]; exact ⟨h1.rd, h1.wr, h1.syms⟩
  clear e2
  refine WP.mono (hex i hi s2 (by rw [g2]; exact h.rdx)) fun s4 o4 => ⟨?_, by rw [o4.keep.gpr (by decide), g2]⟩
  refine {
    keep := ((h.keep.trans (show Keep [] s s2 from ⟨fun r _ => by rw [g2], k2.1, k2.2.1⟩)).trans o4.keep).mono (by decide)
    syms := by rw [o4.syms, k2.2.2, h.syms]
    rdx := o4.val
    vec := fun r hr e he => by rw [One.wd o4 r e he, z2, h1.other r hr e he, h.vec r hr e he]
    frame := by rw [o4.mem, m2]; exact h.frame.writeW (List.mem_singleton_self _) _ hin
    done := fun j hj => ?_ }
  rw [o4.mem, m2, wordAt_cell _ _ _ _ hi (by omega_using [hi, hj])]
  split
  · rename_i hji
    have w := v1 (j % 16) (by omega_using [])
    rwa [show 16 * i + j % 16 = j by omega_using [hji]] at w
  · rename_i hji
    exact h.done j (by omega_using [hj, hji])

/-! ## What holds throughout a function -/

/-- `s₀` with other values in the registers `rs` and the memory `W`, the address of the table, and `q`. -/
structure Base (rs : List Reg) (W : List Region) (s₀ s : State) : Prop where
  keep : Keep rs s₀ s
  frame : Frame W s₀.mem s.mem
  r9 : s.gpr .r9 = s.syms yTbl
  q : ∀ e < 16, wd s .xmm15 e = 3329#16

section
variable {rs : List Reg} {W : List Region} {s₀ s s' : State}

theorem Base.one (h : Base rs W s₀ s) {r : Reg} {v : BitVec 64} (o : One r v s s') (hr : r ∈ rs) (h9 : r ≠ .r9) : Base rs W s₀ s' where
  keep := (h.keep.trans o.keep).mono fun r' hr' => (List.mem_append.mp hr').elim id fun h => by rw [List.mem_singleton.mp h]; exact hr
  frame := by rw [o.mem]; exact h.frame
  r9 := by rw [o.keep.gpr (by simpa using Ne.symm h9), o.syms]; exact h.r9
  q e he := (One.wd o _ e he).trans (h.q e he)

theorem Base.same (h : Base rs W s₀ s) {ds : List XReg} (u : Same ds s s') (hd : .xmm15 ∉ ds) : Base rs W s₀ s' where
  keep := (h.keep.trans (show Keep [] s s' from ⟨fun r _ => by rw [u.gpr], u.rd, u.wr⟩)).mono (by simp)
  frame := by rw [u.mem]; exact h.frame
  r9 := by rw [u.gpr, u.syms]; exact h.r9
  q e he := by rw [u.other _ hd e he]; exact h.q e he

theorem Base.left (h : Base rs W s₀ s) {cs : List (XReg × Nat)} {rs' : List Reg} {W' : List Region} (K : Left cs rs' W' s s')
    (hr : ∀ r ∈ rs', r ∈ rs) (h9 : .r9 ∉ rs') (ho : ∀ r ∈ W', ∃ r' ∈ W, Region.Sub r r') : Base rs W s₀ s' where
  keep := (h.keep.trans K.keep).mono fun r hr' => (List.mem_append.mp hr').elim id (hr r)
  frame := h.frame.trans (K.frame.sub ho)
  r9 := by rw [K.keep.gpr h9, K.syms]; exact h.r9
  q := K.q

end

/-! ## Transforms in a loop -/

/-- `nttB`: the transform at `rcx` to `r11`, and the pointers to the next ones. -/
theorem nttBG_ok {F : Poly} {s : State} (h9 : s.gpr .r9 = s.syms yTbl)
    (hq : ∀ e < 16, wd s .xmm15 e = 3329#16) (hk : Consts gCs s) (hp : Covers [wR (s.gpr .rcx)] (s.rd ++ s.wr))
    (ho : Covers [pR (s.gpr .r11)] s.wr) (hs : (wR (s.gpr .rcx)).Disjoint (pR (s.gpr .r11)))
    (hF : ∀ i < 256, Rep 1 (wordAt s.mem (s.gpr .rcx) i) F[i]!) :
    WP isa (nttB Y.fwdG) s fun s' => Left gCs [.rax, .rcx, .r11] [pR (s.gpr .r11)] s s' ∧ s'.gpr .rcx = s.gpr .rcx + BitVec.ofNat 64 512 ∧
      s'.gpr .r11 = s.gpr .r11 + BitVec.ofNat 64 1024 ∧ Fac s'.mem (s.gpr .r11) (VG.Spec.MlKem.ntt F) := by
  refine WP.seq (WP.mono (nttG_ok (by decide) h9 hq hk hp ho hs hF) fun s1 ⟨l1, g1, f1⟩ => ?_)
  refine WP.mono (Z.add2_ok s1 .rcx .r11 (c := 512) (c' := 512) (by decide) (by decide)) fun s3 ⟨s2, o2, o3⟩ => ?_
  have l1' : Left gCs [.rax, .rcx, .r11] [pR (s.gpr .r11)] s s1 := { l1 with keep := l1.keep.mono (by decide) }
  refine ⟨(l1'.one o2 (by decide)).one o3 (by decide), ?_, ?_, by rw [o3.mem, o2.mem]; exact f1⟩
  · rw [o3.keep.gpr (by decide), o2.val, l1.keep.gpr (by decide)]
  · rw [o3.val, o2.keep.gpr (by decide), g1, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem nttBW_ok {F : Poly} {s : State} (h9 : s.gpr .r9 = s.syms yTbl)
    (hq : ∀ e < 16, wd s .xmm15 e = 3329#16) (hp : Covers [wR (s.gpr .rcx)] (s.rd ++ s.wr))
    (ho : Covers [wR (s.gpr .r11)] s.wr) (hs : (wR (s.gpr .rcx)).Disjoint (wR (s.gpr .r11)))
    (hF : ∀ i < 256, Rep 1 (wordAt s.mem (s.gpr .rcx) i) F[i]!) :
    WP isa (nttB Y.fwdW) s fun s' => Left [] [.rax, .rcx, .r11] [wR (s.gpr .r11)] s s' ∧ s'.gpr .rcx = s.gpr .rcx + BitVec.ofNat 64 512 ∧
      s'.gpr .r11 = s.gpr .r11 + BitVec.ofNat 64 1024 ∧ ∀ i < 256, Rep 8 (wordAt s'.mem (s.gpr .r11) i) (VG.Spec.MlKem.ntt F)[i]! := by
  refine WP.seq (WP.mono (nttW_ok (by decide) h9 hq hp ho hs hF) fun s1 ⟨l1, g1, f1⟩ => ?_)
  refine WP.mono (Z.add2_ok s1 .rcx .r11 (c := 512) (c' := 512) (by decide) (by decide)) fun s3 ⟨s2, o2, o3⟩ => ?_
  have l1' : Left [] [.rax, .rcx, .r11] [wR (s.gpr .r11)] s s1 := { l1 with keep := l1.keep.mono (by decide) }
  refine ⟨(l1'.one o2 (by decide)).one o3 (by decide), ?_, ?_, by rw [o3.mem, o2.mem]; exact f1⟩
  · rw [o3.keep.gpr (by decide), o2.val, l1.keep.gpr (by decide)]
  · rw [o3.val, o2.keep.gpr (by decide), g1, BitVec.add_assoc, ← BitVec.ofNat_add]

/-! ## The first factors -/

theorem ld16_ok {s : State} {i o : Nat} {P : Addr} {f : Poly} {r : Reg} (hi : i < 16) (hr : s.gpr .rax = BitVec.ofNat 64 (32 * 1 * i))
    (hP : s.gpr r + BitVec.ofNat 64 o = P) (hc : Covers [wR P] (s.rd ++ s.wr)) (hf : ∀ e < 256, (wordAt s.mem P e).toNat = (f[e]!).val) :
    LdOk [yld .xmm0 (ax r o)] f i s := fun s1 h1 => by
  have ea1 : s1.ea (ax r o) = cell P i := by
    rw [ea_ax _ _ (w := 1) (i := i) (by rw [h1.gpr]; exact hr), h1.gpr, BitVec.ofNat_add, ← BitVec.add_assoc, hP]
  refine WP.mono (yld_ok (by
    rw [ea1, h1.rd, h1.wr]
    exact hc _ _ ⟨_, List.mem_singleton_self _, Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])⟩)) fun s2 u2 =>
      ⟨u2.same.mono (by decide), fun e he => ?_⟩
  rw [u2.val e he, ea1, h1.mem, cell_word]
  exact .of_can (hf _ (by omega_using [hi, he]))

end VG.Proof.MlKem.X86_64.Y
