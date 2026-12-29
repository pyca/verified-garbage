module

public import VerifiedGarbage.Impl.MlKem.X86_64.DecAvx2
public import VerifiedGarbage.Proof.MlKem.X86_64.Avx2Bits
public import VerifiedGarbage.Proof.MlKem.X86_64.Dec512
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Words
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Lit

/-!
# ML-KEM on x86-64: K-PKE decryption with AVX2

In the steps of `Dec512.lean`. Where the bits of the fields go is checked by
evaluation (`Avx2Bits.lean`).
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64.Y

open VG VG.X86_64 VG.Impl.MlKem.X86_64 VG.Impl.MlKem.X86_64.Y
open VG.Impl.MlKem.X86_64.Z (ax r10Loop)
open VG.Spec.MlKem (Zq Poly)
open VG.Proof.MlKem.X86_64 (Rep wordAt wAddr pR)
open VG.Proof.MlKem.X86_64.NttR (wd)
open VG.Spec.Sha3 (bytesAt)
open DecMul (cov_one)
open Z (One Near num word_num d12_get add_ok add2_ok mov_ok sub_ok r10Loop_ok rcxLoop_ok wordAt_off PS dcRegs cxP ctB skB uC uC_get uH wH wP vC vC_get mF mB m_bytes
  ct_frame sk_frame words_keep dotK_acc one_bit sub_can)
open VG.Proof.MlKem (dcS)

/-! ## Loads, bit by bit -/

/-- `n` bytes of those at `P`, from byte `k`. -/
theorem read_num (m : Mem) (P : Addr) {k n N : Nat} (h : k + 2 * n ≤ N) :
    (m.readW (P + BitVec.ofNat 64 k) (16 * n)).toNat = num (bytesAt m P N) / 2 ^ (8 * k) % 2 ^ (16 * n) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : i < 16 * n
  · have a := readW_extract (k := 2 * (i / 16)) (n := 2) m (P + BitVec.ofNat 64 k) (w := 16 * n) (by omega_using [hi])
    have b := word_num m P (k := k + 2 * (i / 16)) (n := N) (by omega_using [hi, h])
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at a
    have a : (_ : BitVec 16) = m.readW _ 16 := a
    rw [← a] at b
    have c := congrArg (·.testBit (i % 16)) b
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, BitVec.extractLsb'_toNat, Nat.testBit_shiftRight,
      decide_eq_true (Nat.mod_lt i (show 0 < 16 by decide)), Bool.true_and] at c
    rw [show 8 * (2 * (i / 16)) + i % 16 = i by omega_using [], show i % 16 + 8 * (k + 2 * (i / 16)) = i + 8 * k by omega_using []] at c
    rw [decide_eq_true hi, Bool.true_and]; exact c
  · rw [decide_eq_false hi, Bool.false_and]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))

/-- `d` bits of a load. -/
theorem field_num {m : Mem} {P : Addr} {k n N o d : Nat} (h : k + 2 * n ≤ N) (hd : o + d ≤ 16 * n) :
    (m.readW (P + BitVec.ofNat 64 k) (16 * n)).toNat / 2 ^ o % 2 ^ d = num (bytesAt m P N) / 2 ^ (8 * k + o) % 2 ^ d := by
  rw [read_num m P h, VG.Proof.MlKem.mod_pow_div_mod _ hd, Nat.div_div_eq_div_mul, ← Nat.pow_add]

/-- The bits of `d`, those of a value of 32 bytes, or of one of 16 in each half. -/
def ini32 (d : XReg) : Bits := fun r l m => bif r == d then .at 0 (128 * l + m) else .bad
def ini16 (d : XReg) : Bits := fun r _ m => bif r == d then .at 0 m else .bad

theorem ini_has {w : Nat} {X : BitVec w} {f : Nat → Nat → Nat} {s : State} {d : XReg} (h : ∀ l < 2, ∀ m < 128, bt s d l m = X.getLsbD (f l m)) :
    Has (fun _ => X) (fun r l m => bif r == d then .at 0 (f l m) else .bad) s := fun r l hl m hm => by
  dsimp only
  rw [cond_eq_ite]
  split
  · rename_i h'; rw [eq_of_beq h']; exact h l hl m hm
  · trivial

theorem yld_has {s : State} {d : XReg} {m : MemOp} (h : InRegions (s.rd ++ s.wr) (s.ea m) 32) :
    WP isa (.block [yld d m]) s fun s' => Same [d] s s' ∧ Has (fun _ => s.mem.readW (s.ea m) (16 * 16)) (ini32 d) s' := by
  refine WP.block_cons_iff.mpr ⟨_, by
    simp only [yld, exec, State.load256]
    rw [ifp h]; rfl, WP.block_nil ?_⟩
  refine ⟨(WUpd.setV s d fun l => (s.mem.readW (s.ea m) 256).extractLsb' (128 * l) 128).same, ini_has fun l hl m hm => ?_⟩
  refine (bt_setV s d (fun l => (s.mem.readW _ 256).extractLsb' (128 * l) 128) m hl).trans ?_
  rw [BitVec.getLsbD_extractLsb', decide_eq_true hm]; rfl

theorem ybc_has {s : State} {d : XReg} {m : MemOp} (h : InRegions (s.rd ++ s.wr) (s.ea m) 16) :
    WP isa (.block [.vbroadcasti128 d m]) s fun s' => Same [d] s s' ∧ Has (fun _ => s.mem.readW (s.ea m) (16 * 8)) (ini16 d) s' := by
  refine WP.block_cons_iff.mpr ⟨_, by
    simp only [exec, State.load128]
    rw [ifp h]; rfl, WP.block_nil ?_⟩
  exact ⟨(WUpd.setV s d fun _ => s.mem.readW (s.ea m) 128).same,
    ini_has fun l hl m' _ => bt_setV s d (fun _ => s.mem.readW (s.ea m) 128) m' hl⟩

/-! ## `Decompress` -/

theorem word_pmulhrsw (a b : BitVec 128) {i : Nat} (hi : i < 8) : word (XBinOp.eval .pmulhrsw a b) i = mulhrs (word a i) (word b i) := by
  rw [show XBinOp.eval .pmulhrsw a b = ofWords fun i => mulhrs (word a i) (word b i) from rfl, word_ofWords _ hi]

theorem upd_mulhrs (s : State) (d a b : XReg) : WUpd s ((VOp.vbin .vpmulhrsw .l256 d a b).exec s) d fun e => mulhrs (wd s a e) (wd s b e) :=
  upd_bin .vpmulhrsw (fun _ _ _ hi => word_pmulhrsw _ _ hi) s d a b

/-- The rounded high product by `q` of `y · 2^(15 - d)`. -/
theorem dc_ok {d y : Nat} (hd : d = 4 ∨ d = 5 ∨ d = 10 ∨ d = 11) (hy : y < 2 ^ d) {x : BitVec 16} (hx : x.toNat = 2 ^ (15 - d) * y) :
    (mulhrs x 3329#16).toNat = (Spec.MlKem.decompress d y).val := by
  have hv : (Spec.MlKem.decompress d y).val = (2 * (3329 * y) + 2 ^ d) / (2 * 2 ^ d) % 3329 := rfl
  have hl : 2 ^ (15 - d) * y < 32768 := by
    have : 2 ^ (15 - d) * y < 2 ^ (15 - d) * 2 ^ d := Nat.mul_lt_mul_of_pos_left hy (Nat.two_pow_pos _)
    rw [← Nat.pow_add, show 15 - d + d = 15 by omega_using [hd]] at this
    exact this
  have hp : (mulWordsSigned x 3329#16).toInt = ((3329 * x.toNat : Nat) : Int) := by
    rw [W.toInt_mulWordsSigned, BitVec.toInt_eq_toNat_of_lt (by omega_using [hx, hl]), show (3329#16).toInt = 3329 by decide]
    omega_using []
  have hn : (mulWordsSigned x 3329#16).toNat = 3329 * x.toNat := by
    have h1 := (mulWordsSigned x 3329#16).isLt
    rw [BitVec.toInt_eq_toNat_cond] at hp
    split at hp <;> omega_using [hp, h1]
  have hm : (mulWordsSigned x 3329#16).msb = false := by
    rw [BitVec.msb_eq_decide, hn]; exact decide_eq_false (by omega_using [hx, hl])
  rw [hv, mulhrs, BitVec.extractLsb'_toNat, BitVec.toNat_add, BitVec.toNat_sshiftRight, hm, hn, hx, show (1 : BitVec 32).toNat = 1 from rfl]
  simp only [Nat.shiftRight_eq_div_pow, ite_false, Bool.false_eq_true]
  clear hn hp hm hv hx hl
  rcases hd with rfl | rfl | rfl | rfl <;> simp only [Nat.reduceSub, Nat.reducePow, Nat.reduceMul] at hy ⊢ <;> omega_using [hy]

/-! ## `u'` -/

/-- The constants of `uFld`, and its operations after the load. -/
def uCs (d : Nat) : List (XReg × Nat) :=
  if d = 10 then [(.xmm5, 235), (.xmm4, 236), (.xmm3, 237)] else [(.xmm5, 238), (.xmm6, 239), (.xmm7, 240), (.xmm4, 241), (.xmm3, 242)]
def uOps (d : Nat) : List VOp :=
  [.vpermq .xmm0 .xmm0 0x94, .vbin .vpshufb .l256 .xmm0 .xmm0 .xmm5] ++
  (if d = 10 then [] else [.vvar .vpsrlvd .l256 .xmm0 .xmm0 .xmm6, .vvar .vpsrlvq .l256 .xmm0 .xmm0 .xmm7]) ++
  [.vbin .vpmullw .l256 .xmm0 .xmm0 .xmm4, .vshift .psrlw .l256 .xmm0 .xmm0 1, .vbin .vpand .l256 .xmm0 .xmm0 .xmm3]

theorem u_bits : words (trace (uCs 10) (ini32 .xmm0) (uOps 10).reverse) .xmm0 (fun _ => 0) (fun e => 10 * e) 10 5 = true ∧
    words (trace (uCs 11) (ini32 .xmm0) (uOps 11).reverse) .xmm0 (fun _ => 0) (fun e => 11 * e) 11 4 = true := by lit_decide

/-- The constants of `sLd`, and its operations between the load and the subtraction of `q`. -/
abbrev sCs : List (XReg × Nat) := [(.xmm5, 199), (.xmm6, 200)]
def sOps (o : BitVec 8) : List VOp :=
  [.vpermq .xmm0 .xmm0 o, .vbin .vpshufb .l256 .xmm0 .xmm0 .xmm5, .vshift .psrlw .l256 .xmm1 .xmm0 4, .vpblendw .l256 .xmm0 .xmm0 .xmm1 0xAA,
    .vbin .vpand .l256 .xmm0 .xmm0 .xmm6]

theorem s_bits : words (trace sCs (ini32 .xmm0) (sOps 0x94).reverse) .xmm0 (fun _ => 0) (fun e => 12 * e) 12 0 = true ∧
    words (trace sCs (ini32 .xmm0) (sOps 0xE9).reverse) .xmm0 (fun _ => 0) (fun e => 64 + 12 * e) 12 0 = true := by lit_decide

/-- The constants of `mBits`, and its first operations. -/
def mCs (d : Nat) : List (XReg × Nat) :=
  let o := if d = 4 then 243 else 246
  [(.xmm5, o), (.xmm6, o + 1), (.xmm7, o + 2)]
def vOps (x : XReg) : List VOp :=
  [.vbin .vpshufb .l256 x x .xmm5, .vbin .vpand .l256 x x .xmm6, .vbin .vpmullw .l256 x x .xmm7]

theorem m_bits : (words (trace (mCs 4) (ini16 .xmm0) (vOps .xmm0).reverse) .xmm0 (fun _ => 0) (fun e => 4 * e) 4 11 = true ∧
    words (trace (mCs 4) (ini16 .xmm1) (.vshift .psrldq .l256 .xmm1 .xmm1 8 :: vOps .xmm1).reverse) .xmm1 (fun _ => 0) (fun e => 64 + 4 * e) 4 11 = true) ∧
    words (trace (mCs 5) (ini16 .xmm0) (vOps .xmm0).reverse) .xmm0 (fun _ => 0) (fun e => 5 * e) 5 10 = true ∧
    words (trace (mCs 5) (ini16 .xmm1) (.vshift .psrldq .l256 .xmm1 .xmm1 6 :: vOps .xmm1).reverse) .xmm1 (fun _ => 0) (fun e => 48 + 5 * e) 5 10 = true := by
  lit_decide

/-- A load and the operations that spread its fields. -/
theorem flds_ok {w : Nat} {X : BitVec w} {ld : List Instr} {I : Bits} {C : List (XReg × Nat)} {x : XReg} {ops : List VOp} {ds : List XReg}
    {o : Nat → Nat} {d lo : Nat} {s : State} (hl : WP isa (.block ld) s fun s' => Same [x] s s' ∧ Has (fun _ => X) I s')
    (hd : ops.mapM dest = some ds) (hn : ∀ p ∈ C, p.1 ∉ x :: ds) (hC : Consts C s)
    (hw : words (trace C I ops.reverse) x (fun _ => 0) o d lo = true) (hlo : lo + d ≤ 16) :
    WP isa (.block (ld ++ ops.map .vop)) s fun s' => Same (x :: ds) s s' ∧ ∀ e < 16, (wd s' x e).toNat = 2 ^ lo * (X.toNat / 2 ^ o e % 2 ^ d) := by
  refine WP.block_append_iff.mpr (WP.mono hl fun s1 ⟨h1, b1⟩ => ?_)
  refine WP.mono (trace_ok (os := []) hd (fun p hp h => hn p hp (List.mem_cons_of_mem _ h))
    (hC.same h1 fun p hp h => hn p hp (by rw [List.mem_singleton.mp h]; exact List.mem_cons_self)) b1) fun s2 ⟨h2, b2⟩ =>
      ⟨h1.trans h2, fun e he => ?_⟩
  rw [List.append_nil] at b2
  exact words_ok b2 hw hlo he

/-- The words of `uStep`. -/
theorem uW_ok {d N k : Nat} {B : List Byte} {P : Addr} (hd : d = 10 ∨ d = 11) {s : State} (hc : Consts (uCs d) s) (hq : ∀ e < 16, wd s .xmm15 e = 3329#16)
    (ha : s.ea (at_ .rdx 0) = P + BitVec.ofNat 64 k) (hB : bytesAt s.mem P N = B) (hk : k + 32 ≤ N) (hin : InRegions (s.rd ++ s.wr) (s.ea (at_ .rdx 0)) 32) :
    WP isa (.block (uFld d ++ ([Y.yb .vpmulhrsw .xmm0 .xmm0 .xmm15] : List Instr)))
      s fun s' => Same [.xmm0] s s' ∧ ∀ e < 16, Rep 1 (wd s' .xmm0 e) (Spec.MlKem.decompress d (num B / 2 ^ (8 * k + d * e) % 2 ^ d)) := by
  have key : WP isa (.block (uFld d)) s fun s' => Same [.xmm0] s s' ∧
      ∀ e < 16, (wd s' .xmm0 e).toNat = 2 ^ (15 - d) * (num B / 2 ^ (8 * k + d * e) % 2 ^ d) := by
    have hl := yld_has (d := .xmm0) hin
    rw [ha] at hl
    subst hB
    rcases hd with rfl | rfl
    · refine WP.mono (flds_ok (ops := uOps 10) hl rfl (by decide) hc u_bits.1 (by decide)) fun s1 ⟨h1, v1⟩ => ⟨h1.mono (by decide), fun e he => ?_⟩
      rw [v1 e he, field_num (n := 16) hk (by omega_using [he])]
    · refine WP.mono (flds_ok (ops := uOps 11) hl rfl (by decide) hc u_bits.2 (by decide)) fun s1 ⟨h1, v1⟩ => ⟨h1.mono (by decide), fun e he => ?_⟩
      rw [v1 e he, field_num (n := 16) hk (by omega_using [he])]
  refine WP.block_append_iff.mpr (WP.mono key fun s1 ⟨h1, v1⟩ => wp_vop (upd_mulhrs s1 .xmm0 .xmm0 .xmm15) fun s2 u2 => WP.block_nil
    ⟨(h1.trans u2.same).mono (by decide), fun e he => .of_can ?_⟩)
  rw [u2.val e he, h1.other .xmm15 (by decide) e he, hq e he]
  exact dc_ok (by omega_using [hd]) (Nat.mod_lt _ (Nat.two_pow_pos _)) (v1 e he)

abbrev DB (L : Kem) (s₀ s : State) : Prop := Base dcRegs [⟨cxP s₀, L.zl⟩] s₀ s

/-- After `i` groups of `u'`. -/
structure UI (L : Kem) (s₀ : State) (i : Nat) (s : State) : Prop extends Base dcRegs [⟨cxP s₀, L.zl⟩] s₀ s where
  c : Consts (uCs L.du) s
  r8 : s.gpr .r8 = cxP s₀ + BitVec.ofNat 64 2048
  rdi : s.gpr .rdi = s₀.gpr .rdi
  rdx : s.gpr .rdx = s₀.gpr .rdx + BitVec.ofNat 64 (2 * L.du * i)
  rcx : s.gpr .rcx = cxP s₀ + BitVec.ofNat 64 (32 * i)
  done : ∀ n < 16 * i, Rep 1 (wordAt s.mem (cxP s₀) n) (uC L s₀ n)

theorem UI.r10 {L : Kem} {s₀ : State} {i : Nat} {v : BitVec 64} {s s' : State} (o : One .r10 v s s') (h : UI L s₀ i s) : UI L s₀ i s' where
  toBase := h.toBase.one o (by decide) (by decide)
  c := h.c.one o
  r8 := by rw [o.keep.gpr (by decide)]; exact h.r8
  rdi := by rw [o.keep.gpr (by decide)]; exact h.rdi
  rdx := by rw [o.keep.gpr (by decide)]; exact h.rdx
  rcx := by rw [o.keep.gpr (by decide)]; exact h.rcx
  done := by rw [o.mem]; exact h.done

theorem uCs_xmm {d : Nat} {r : XReg} (hr : r ∈ [XReg.xmm0, .xmm1, .xmm15]) : ∀ p ∈ uCs d, p.1 ≠ r := by
  have : ∀ r ∈ [XReg.xmm0, .xmm1, .xmm15], (∀ p ∈ uCs 10, p.1 ≠ r) ∧ ∀ p ∈ uCs 11, p.1 ≠ r := by decide
  by_cases h : d = 10
  · subst h; exact (this r hr).1
  · rw [show uCs d = uCs 11 by rw [uCs, uCs, ifn h, ifn (by decide)]]; exact (this r hr).2

/-- A store of a register to a cell, seen as a state. -/
theorem yst_as {s : State} {r : XReg} {m : MemOp} {a : Addr} (ha : s.ea m = a) (h : InRegions s.wr a 32) :
    WP isa (.block [yst m r]) s fun s' => Same [] s { s' with mem := s.mem } ∧ s'.mem = s.mem.writeW a (s.ymm r) := by
  subst ha
  refine WP.mono (yst_ok h) fun s' e => ?_
  subst e
  exact ⟨Same.refl _ _, rfl⟩

/-- The words from `p` on after a store to the `i`-th 16 of them. -/
theorem word_store (m : Mem) (p : Addr) {i N : Nat} (hi : 16 * i + 16 ≤ 32768) (s : State) (r : XReg) (hN : N < 32768) :
    wordAt (m.writeW (p + BitVec.ofNat 64 (32 * i)) (s.ymm r)) p N = if N / 16 = i then wd s r (N % 16) else wordAt m p N := by
  split
  · rename_i h
    rw [← wordAt_yst m (p + BitVec.ofNat 64 (32 * i)) s r (Nat.mod_lt _ (by decide)), show 32 * i = 2 * (16 * i) by omega_using [], wordAt_off,
      show 16 * i + N % 16 = N by omega_using [h]]
  · rename_i h
    have hf : Frame [⟨p + BitVec.ofNat 64 (32 * i), 32⟩] m (m.writeW (p + BitVec.ofNat 64 (32 * i)) (s.ymm r)) :=
      (Frame.refl [⟨_, 32⟩] m).writeW (w := 256) (List.mem_singleton_self _) (s.ymm r) (Region.contains_self _ _)
    exact hf.readW (r := ⟨p + BitVec.ofNat 64 (2 * N), 2⟩) (w := 16) (Region.contains_self _ _)
      (fun R hR => by rw [List.mem_singleton.mp hR]; exact Offset.disjoint _ (by omega_using [h]) (by omega_using [hN]) (by omega_using [hi])) (by decide)

/-- `Base` after a change to registers and memory. -/
theorem Base.wrs {rs : List Reg} {W : List Region} {s₀ s s' : State} {ds : List XReg} (h : Base rs W s₀ s) (e : Same ds s { s' with mem := s.mem })
    (hd : .xmm15 ∉ ds) (hf : Frame W s₀.mem s'.mem) : Base rs W s₀ s' where
  keep := by
    have g : s'.gpr = s.gpr := e.gpr
    exact ⟨fun r hr => by rw [g]; exact h.keep.gpr hr, e.rd.trans h.keep.2.1, e.wr.trans h.keep.2.2⟩
  frame := hf
  r9 := by rw [show s'.gpr = s.gpr from e.gpr, show s'.syms = s.syms from e.syms]; exact h.r9
  q := fun i hi => (e.other _ hd i hi).trans (h.q i hi)

/-- `Base` after a change to memory. -/
theorem Base.wr {rs : List Reg} {W : List Region} {s₀ s s' : State} (h : Base rs W s₀ s) (e : Same [] s { s' with mem := s.mem }) (hf : Frame W s₀.mem s'.mem) :
    Base rs W s₀ s' := h.wrs e List.not_mem_nil hf

section
variable {L : Kem} {s₀ : State} (hp : (kpkeDecK L).pre s₀) (W : PS L)
include hp W

omit W in
/-- Part of the working space. -/
theorem in_cx {s : State} (h : DB L s₀ s) {a : Addr} {o n : Nat} (ha : a = cxP s₀ + BitVec.ofNat 64 o) (ho : o + n ≤ L.zl) (hn : 0 < n) :
    InRegions s.wr a n := by
  rw [ha, h.keep.2.2, hp.2.1]
  exact ⟨_, by simp, Offset.contains_base _ ho (by have := hp.2.2.2.2.2.2.2.2.2.2.2.2; omega_using [this, ho, hn])⟩

theorem u_step {i : Nat} (hi : i < 16 * L.k) {s : State} (h : UI L s₀ i s) :
    WP isa (.block (uStep L.du)) s fun s' => UI L s₀ (i + 1) s' ∧ s'.gpr .r10 = s.gpr .r10 := by
  obtain ⟨hct0, hct, hct', hk, hdu, hdv, _⟩ := W.ct
  have hb : 2 * L.du * i + 32 ≤ L.ctLen := by
    have : 2 * L.du * i + 2 * L.du ≤ 2 * L.du * (16 * L.k) := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
    rw [show 2 * L.du * (16 * L.k) = 32 * L.du * L.k by rw [← Nat.mul_assoc, Nat.mul_right_comm 2]] at this
    omega_using [this, hct0, hdu, hdv]
  have ea : s.ea (at_ .rdx 0) = s₀.gpr .rdx + BitVec.ofNat 64 (2 * L.du * i) := by rw [ea_at, add_ofNat_zero, h.rdx]
  rw [show uStep L.du = (uFld L.du ++ ([Y.yb .vpmulhrsw .xmm0 .xmm0 .xmm15] : List Instr)) ++
      (([yst (at_ .rcx 0) .xmm0] : List Instr) ++
        ([.alu .add .rdx (.imm (BitVec.ofNat 32 (2 * L.du))), .alu .add .rcx (.imm 32)] : List Instr)) by rw [uStep, List.append_assoc]; rfl, WP.block_append_iff]
  refine WP.mono (uW_ok (N := L.ctLen) (B := ctB L s₀) hdu h.c h.q ea ?_ hb ?_) fun s1 ⟨h1, v1⟩ => ?_
  · exact ct_frame hp W h.frame fun r hr => by rw [List.mem_singleton.mp hr]; exact fun _ h => h
  · rw [ea, h.keep.2.1, hp.1]
    exact ⟨_, List.mem_append_left _ (by simp), Offset.contains_base _ hb (by omega_using [hct', hb])⟩
  have ec : s1.ea (at_ .rcx 0) = cxP s₀ + BitVec.ofNat 64 (32 * i) := by rw [ea_at, add_ofNat_zero, h1.gpr, h.rcx]
  have b1 := h.toBase.same h1 (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (yst_as ec (in_cx hp b1 rfl (by omega_using [hi, hk]) (by decide))) fun s2 ⟨e2, m2⟩ => ?_
  have g2 : s2.gpr = s.gpr := e2.gpr.trans h1.gpr
  have b2 : DB L s₀ s2 := b1.wr e2 (by
    rw [m2]; exact b1.frame.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using [hi, hk]) (by omega_using [hi, hk])))
  have c2 : Consts (uCs L.du) s2 := fun p hp e he => (e2.other _ List.not_mem_nil e he).trans
    ((h.c.same h1 fun p hp h => uCs_xmm (by decide) p hp (List.mem_singleton.mp h)) p hp e he)
  have d2 : ∀ n < 16 * (i + 1), Rep 1 (wordAt s2.mem (cxP s₀) n) (uC L s₀ n) := fun n hn => by
    rw [m2, h1.mem, word_store _ _ (by omega_using [hi, hk]) _ _ (by omega_using [hn, hi, hk])]
    split
    · rename_i hni
      have := v1 (n % 16) (by omega_using [])
      rw [show 8 * (2 * L.du * i) + L.du * (n % 16) = L.du * n by
        conv => rhs; rw [← Nat.div_add_mod n 16, hni, Nat.mul_add]
        rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm L.du 16]] at this
      exact this
    · exact h.done n (by omega_using [hn, ‹¬ n / 16 = i›])
  refine WP.mono (add2_ok s2 .rdx .rcx (c := 2 * L.du) (c' := 32) (by omega_using [hdu]) (by decide)) fun s4 ⟨s3, o3, o4⟩ => ⟨?_, by
    rw [o4.keep.gpr (by decide), o3.keep.gpr (by decide), g2]⟩
  exact {
    toBase := (b2.one o3 (by decide) (by decide)).one o4 (by decide) (by decide)
    c := (c2.one o3).one o4
    r8 := by rw [o4.keep.gpr (by decide), o3.keep.gpr (by decide), g2]; exact h.r8
    rdi := by rw [o4.keep.gpr (by decide), o3.keep.gpr (by decide), g2]; exact h.rdi
    rdx := by rw [o4.keep.gpr (by decide), o3.val, g2, h.rdx]; exact ptr_step ..
    rcx := by rw [o4.val, o3.keep.gpr (by decide), g2, h.rcx]; exact ptr_step ..
    done := by rw [o4.mem, o3.mem]; exact d2 }

end

/-! ## The transforms of `u'` -/

/-- After `j` transforms. -/
structure TI (L : Kem) (s₀ : State) (j : Nat) (s : State) : Prop extends Base dcRegs [⟨cxP s₀, L.zl⟩] s₀ s where
  c : Consts gCs s
  r8 : s.gpr .r8 = cxP s₀ + BitVec.ofNat 64 2048
  rdi : s.gpr .rdi = s₀.gpr .rdi
  rdx : s.gpr .rdx = s₀.gpr .rdx + BitVec.ofNat 64 (32 * L.du * L.k)
  rcx : s.gpr .rcx = cxP s₀ + BitVec.ofNat 64 (512 * j)
  r11 : s.gpr .r11 = cxP s₀ + BitVec.ofNat 64 (2048 + 1024 * j)
  words : ∀ n < 256 * L.k, Rep 1 (wordAt s.mem (cxP s₀) n) (uC L s₀ n)
  fac : ∀ j' < j, Z.Fac s.mem (cxP s₀ + BitVec.ofNat 64 (2048 + 1024 * j')) (uH L s₀ j')

theorem TI.r10 {L : Kem} {s₀ : State} {i : Nat} {v : BitVec 64} {s s' : State} (o : One .r10 v s s') (h : TI L s₀ i s) : TI L s₀ i s' where
  toBase := h.toBase.one o (by decide) (by decide)
  c := h.c.one o
  r8 := by rw [o.keep.gpr (by decide)]; exact h.r8
  rdi := by rw [o.keep.gpr (by decide)]; exact h.rdi
  rdx := by rw [o.keep.gpr (by decide)]; exact h.rdx
  rcx := by rw [o.keep.gpr (by decide)]; exact h.rcx
  r11 := by rw [o.keep.gpr (by decide)]; exact h.r11
  words := by rw [o.mem]; exact h.words
  fac := by rw [o.mem]; exact h.fac

section
variable {L : Kem} {s₀ : State} (hp : (kpkeDecK L).pre s₀) (W : PS L)
include hp W

theorem t_step {j : Nat} (hj : j < L.k) {s : State} (h : TI L s₀ j s) :
    WP isa (nttB Y.fwdG) s fun s' => TI L s₀ (j + 1) s' ∧ s'.gpr .r10 = s.gpr .r10 := by
  obtain ⟨_, hct, hct', hk, hdu, _, _⟩ := W.ct
  refine WP.mono (nttBG_ok (F := VG.Proof.MlKem.KPke.dcU L.p (ctB L s₀) j) h.r9 h.q h.c ?_ ?_ ?_ fun i hi => ?_) fun s1 ⟨K, g1, g2, F⟩ => ?_
  · rw [h.rcx, h.keep.2.2, h.keep.2.1, hp.2.1]
    exact (cov_one (R := ⟨cxP s₀, L.zl⟩) (by simp) (Offset.contains_base _ (by omega_using [hj, hk]) (by omega_using [hj, hk])))
  · rw [h.r11, h.keep.2.2, hp.2.1]
    exact (cov_one (R := ⟨cxP s₀, L.zl⟩) (by simp) (Offset.contains_base _ (by omega_using [hj, hk]) (by omega_using [hj, hk])))
  · rw [h.rcx, h.r11]; exact Offset.disjoint _ (by omega_using [hj, hk]) (by omega_using [hj, hk]) (by omega_using [hj, hk])
  · rw [h.rcx, show 512 * j = 2 * (256 * j) by omega_using [], wordAt_off, uC_get L s₀ (by omega_using [hdu]) j hi]
    exact h.words _ (by omega_using [hj, hi])
  rw [h.r11] at K F g2
  refine ⟨?_, K.keep.gpr (by decide)⟩
  exact {
    toBase := h.toBase.left K (by decide) (by decide) fun r hr => ⟨_, List.mem_singleton_self _, by
      rw [List.mem_singleton.mp hr]; exact Offset.sub_base _ (by omega_using [hj, hk])⟩
    c := K.cs
    r8 := by rw [K.keep.gpr (by decide)]; exact h.r8
    rdi := by rw [K.keep.gpr (by decide)]; exact h.rdi
    rdx := by rw [K.keep.gpr (by decide)]; exact h.rdx
    rcx := by rw [g1, h.rcx]; exact ptr_step ..
    r11 := by rw [g2, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc, ← Nat.mul_succ]
    words := fun n hn => by rw [words_keep K.frame (by omega_using []) (by omega_using [hj, hk]) (by omega_using [hn, hk])]; exact h.words n hn
    fac := fun j' hj' => by
      by_cases e : j' = j
      · subst e; exact F
      · exact (h.fac j' (by omega_using [hj', e])).frame K.frame fun r hr => by
          rw [List.mem_singleton.mp hr]
          exact Offset.disjoint _ (by omega_using [hj', e]) (by omega_using [hj', hj, hk]) (by omega_using [hj, hk]) }

end

/-! ## The product with `ŝ` -/

theorem near12 {w : BitVec 16} {x : Zq} {v : Nat} (hw : w.toNat = v) (hv : v < 4096) (hx : x.val = v % 3329) : Near (w - 3329#16) x := by
  have h2 : w.toInt = v := by rw [BitVec.toInt_eq_toNat_of_lt (by omega_using [hw, hv]), hw]
  have h3 := W.toInt_sub16 (a := w) (b := 3329#16) (by rw [h2, show (3329#16).toInt = 3329 by decide]; omega_using [])
    (by rw [h2, show (3329#16).toInt = 3329 by decide]; omega_using [hv])
  rw [h2, show (3329#16).toInt = 3329 by decide] at h3
  rw [Near, h3, hx]
  omega_using [hv]

theorem sLd_ok {B : List Byte} {P : Addr} {n j b : Nat} (hb : b < 16) (hn : 384 * j + 384 ≤ n) (hn0 : 400 ≤ n) (hn' : n ≤ 1536) {s : State}
    (hc : Consts sCs s) (hq : ∀ e < 16, wd s .xmm15 e = 3329#16)
    (hB : bytesAt s.mem P n = B) (hd : s.gpr .rdx = P + BitVec.ofNat 64 (24 * b)) (hin : Covers [⟨P, n⟩] (s.rd ++ s.wr)) :
    LdOk (sLd j) (dcS B j) b s := fun s1 h1 => by
  have hc1 : Consts sCs s1 := hc.same h1 (by decide)
  have key : ∀ (o : BitVec 8) (k t : Nat), k + 32 ≤ n → 8 * k + t = 8 * (384 * j + 24 * b) → t ≤ 64 →
      words (trace sCs (ini32 .xmm0) (sOps o).reverse) .xmm0 (fun _ => 0) (fun e => t + 12 * e) 12 0 = true →
      ∀ m, s1.ea m = P + BitVec.ofNat 64 k →
      WP isa (.block (([yld .xmm0 m] : List Instr) ++ (sOps o).map .vop ++ ([Y.yb .vpsubw .xmm0 .xmm0 .xmm15] : List Instr))) s1 fun s2 =>
        Same [.xmm0, .xmm1, .xmm2] s1 s2 ∧ ∀ e < 16, Near (wd s2 .xmm0 e) (dcS B j)[16 * b + e]! := fun o k t hk ht ht' hw m ha => by
    have hl := yld_has (d := .xmm0) (s := s1) (m := m) (by
      rw [ha, h1.rd, h1.wr]
      exact hin _ _ ⟨_, List.mem_singleton_self _, Offset.contains_base _ hk (by omega_using [hk, hn'])⟩)
    rw [ha, h1.mem] at hl
    refine WP.block_append_iff.mpr (WP.mono (flds_ok (ops := sOps o) hl rfl (by decide) hc1 hw (by decide)) fun s2 ⟨h2, v2⟩ =>
      wp_vop (upd_subw s2 .xmm0 .xmm0 .xmm15) fun s3 u3 => WP.block_nil ⟨(h2.trans u3.same).mono (by decide), fun e he => ?_⟩)
    have v := v2 e he
    rw [field_num (n := 16) hk (by omega_using [he, ht']), hB, Nat.pow_zero, Nat.one_mul, ← Nat.add_assoc, ht] at v
    rw [u3.val e he, h2.other .xmm15 (by decide) e he, h1.other .xmm15 (by decide) e he, hq e he]
    refine near12 v (Nat.mod_lt _ (by decide)) ?_
    rw [dcS, d12_get _ _ (by omega_using [hb, he]), Nat.div_div_eq_div_mul, ← Nat.pow_add,
      show 8 * (384 * j) + 12 * (16 * b + e) = 8 * (384 * j + 24 * b) + 12 * e by omega_using []]
  by_cases h0 : j = 0
  · subst h0
    exact key 0x94 (24 * b) 0 (by omega_using [hb, hn0]) (by omega_using []) (by decide)
      (by simp only [Nat.zero_add]; exact s_bits.1) (at_ .rdx 0) (by rw [ea_at, add_ofNat_zero, h1.gpr, hd])
  · rw [sLd, ifn h0]
    exact key 0xE9 (384 * j - 8 + 24 * b) 64 (by omega_using [hb, hn, h0]) (by omega_using [h0]) (by decide) s_bits.2 (at_ .rdx (384 * j - 8)) (by
      rw [ea_at, h1.gpr, hd, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm])

/-- The constants of `row12`. -/
abbrev rCs : List (XReg × Nat) := sCs ++ tCs

theorem sRows_ok {s : State} (h9 : s.gpr .r9 = s.syms yTbl) :
    WP isa (.block (sRows ++ tRows)) s fun s' => Same [.xmm5, .xmm6, .xmm13, .xmm14] s s' ∧ Consts rCs s' :=
  rows_set rCs (by decide) (by decide) h9

/-- After the product. -/
structure WI (L : Kem) (s₀ s : State) : Prop extends Base dcRegs [⟨cxP s₀, L.zl⟩] s₀ s where
  rdi : s.gpr .rdi = wP L s₀
  r10 : s.gpr .r10 = s₀.gpr .rdi
  r11 : s.gpr .r11 = s₀.gpr .rdx + BitVec.ofNat 64 (32 * L.du * L.k)
  words : ∀ i < 256, Rep 1 (wordAt s.mem (wP L s₀) i) (wH L s₀)[i]!

section
variable {L : Kem} {s₀ : State} (hp : (kpkeDecK L).pre s₀) (W : PS L)
include hp W

theorem row12_ok {s : State} (h : Base dcRegs [⟨cxP s₀, L.zl⟩] s₀ s) (hc : Consts rCs s) (h8 : s.gpr .r8 = cxP s₀ + BitVec.ofNat 64 2048)
    (hdi : s.gpr .rdi = wP L s₀) (hdx : s.gpr .rdx = s₀.gpr .rsi) (h10 : s.gpr .r10 = s₀.gpr .rdi)
    (h11 : s.gpr .r11 = s₀.gpr .rdx + BitVec.ofNat 64 (32 * L.du * L.k))
    (hf : ∀ j < L.k, Z.Fac s.mem (cxP s₀ + BitVec.ofNat 64 (2048 + 1024 * j)) (uH L s₀ j)) :
    WP isa (row12 L.k) s (WI L s₀) := by
  obtain ⟨_, _, _, hk, _, _, _⟩ := W.ct
  have h8' : ∀ j, s.gpr .r8 + BitVec.ofNat 64 (1024 * j) = cxP s₀ + BitVec.ofNat 64 (2048 + 1024 * j) := fun j => by
    rw [h8, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hsw : Region.Sub (wR (wP L s₀)) ⟨cxP s₀, L.zl⟩ := Offset.sub_base _ (by omega_using [hk])
  have hcs : Consts sCs s := hc.mono fun p h => List.mem_append_left _ h
  refine WP.mono (rowLoop_ok (ld := sLd) (ex := [.alu .add .rdx (.imm 24)]) (f := dcS (skB L s₀)) (g := uH L s₀)
    (D := fun b => s₀.gpr .rsi + BitVec.ofNat 64 (24 * b))
    (by omega_using [hk]) (by omega_using [hk]) (dotK_acc _ _ _) (by rw [hdx, Nat.mul_zero, add_ofNat_zero])
    (hc.mono fun p h => List.mem_append_right _ h) (fun j hj => by rw [h8']; exact hf j hj)
    (fun j hj => by rw [h8', hdi]; exact Offset.disjoint _ (by omega_using [hj]) (by omega_using [hj, hk]) (by omega_using [hk])) ?_ ?_
    (fun b hb u r _ j hj => ?_) fun b _ u hu => ?_) fun s1 r => ?_
  · rw [h8, h.keep.2.2, h.keep.2.1, hp.2.1]
    exact (cov_one (R := ⟨cxP s₀, L.zl⟩) (by simp) (Offset.contains_base _ (by omega_using [hk]) (by omega_using [hk])))
  · rw [hdi, h.keep.2.2, hp.2.1]
    exact (cov_one (R := ⟨cxP s₀, L.zl⟩) (by simp) (Offset.contains_base _ (by omega_using [hk]) (by omega_using [hk])))
  · refine sLd_ok (P := s₀.gpr .rsi) (n := 384 * L.k) hb (by omega_using [hj]) (by omega_using [hk]) (by omega_using [hk])
      (fun p hp e he => (r.vec _ ((by decide : ∀ p ∈ sCs, p.1 ∉ tmps) p hp) e he).trans (hcs p hp e he))
      (fun e he => (r.vec _ (by decide) e he).trans (h.q e he)) ?_ r.rdx ?_
    · refine sk_frame hp W (h.frame.trans (r.frame.sub fun r hr => ?_)) fun r hr => by rw [List.mem_singleton.mp hr]; exact fun _ h => h
      rw [List.mem_singleton.mp hr, hdi]; exact ⟨_, List.mem_singleton_self _, hsw⟩
    · rw [r.keep.2.1, h.keep.2.1, hp.1]
      have := Offset.contains_base (s₀.gpr .rsi) (n := 384 * L.k) (d := 0) (k := 384 * L.k) (by omega_using []) (by omega_using [hk])
      rw [add_ofNat_zero] at this
      exact cov_one (R := ⟨s₀.gpr .rsi, 384 * L.k⟩) (by simp) this
  · have := add_ok u .rdx (c := 24) (by decide)
    rw [hu, ptr_step] at this
    exact this
  · have hfr := r.frame
    have hd := r.done
    rw [hdi] at hfr hd
    exact {
      keep := (h.keep.trans r.keep).mono (by decide)
      frame := h.frame.trans (hfr.sub fun r hr => by rw [List.mem_singleton.mp hr]; exact ⟨_, List.mem_singleton_self _, hsw⟩)
      r9 := by rw [r.keep.gpr (by decide), r.syms]; exact h.r9
      q := fun e he => by rw [r.vec _ (by decide) e he]; exact h.q e he
      rdi := by rw [r.keep.gpr (by decide)]; exact hdi
      r10 := by rw [r.keep.gpr (by decide)]; exact h10
      r11 := by rw [r.keep.gpr (by decide)]; exact h11
      words := fun i hi => hd i (by omega_using [hi]) }

end

/-! ## `m` -/

/-- The end of `mBits`. -/
def mRest (x : XReg) (m : MemOp) : List Instr :=
  [Y.yb .vpmulhrsw x x .xmm15, yld .xmm2 m] ++ cadd .xmm2 .xmm3 ++ [Y.yb .vpsubw x x .xmm2] ++ cadd x .xmm3 ++
  [Y.yb .vpsubw .xmm3 .xmm8 x, Y.yb .vpsubw x x .xmm9, Y.yb .vpand x x .xmm3, ysh .psraw x x 15]

/-- Ones or zeros. -/
def flag (b : Bool) : BitVec 16 := if b then 65535#16 else 0

theorem sra15 (y : BitVec 16) : y.sshiftRight (min (15 : BitVec 8).toNat 16) = flag y.msb := by
  apply BitVec.eq_of_getLsbD_eq; intro t ht
  rw [BitVec.getLsbD_sshiftRight, show min (15 : BitVec 8).toNat 16 = 15 from rfl, decide_eq_false (by omega_using [ht]), flag]
  have h : ∀ t < 16, (65535#16).getLsbD t = true := by decide
  cases hm : y.msb
  · by_cases h0 : t = 0
    · subst h0; rw [BitVec.msb_eq_getLsbD_last] at hm; simpa using hm
    · rw [ifn (show ¬ 15 + t < 16 by omega_using [h0])]; simp
  · by_cases h0 : t = 0
    · subst h0; rw [BitVec.msb_eq_getLsbD_last] at hm; simpa using hm
    · rw [ifn (show ¬ 15 + t < 16 by omega_using [h0])]; simp [h t ht]

/-- The constants of `mRest`. -/
abbrev bCs : List (XReg × Nat) := [(.xmm8, 249), (.xmm9, 250)]

theorem b_rows : ∀ e < 16, rowW 249 e = 832#16 ∧ rowW 250 e = 2497#16 := by decide +kernel

theorem mRest_ok {d : Nat} (hd : d = 4 ∨ d = 5) {x : XReg} (hx : x = .xmm0 ∨ x = .xmm1) {m : MemOp} {s : State} (hc : Consts bCs s)
    (hq : ∀ e < 16, wd s .xmm15 e = 3329#16) {y : Nat → Nat} {w : Nat → Zq} (hy : ∀ e < 16, y e < 2 ^ d ∧ (wd s x e).toNat = 2 ^ (15 - d) * y e)
    (hin : InRegions (s.rd ++ s.wr) (s.ea m) 32) (hw : ∀ e < 16, Rep 1 (wordAt s.mem (s.ea m) e) (w e)) :
    WP isa (.block (mRest x m)) s fun s' => Same [x, .xmm2, .xmm3] s s' ∧
      ∀ e < 16, wd s' x e = flag (decide (Spec.MlKem.compress 1 (Spec.MlKem.decompress d (y e) - w e) = 1)) := by
  have x2 : x ≠ .xmm2 := by rcases hx with rfl | rfl <;> decide
  have x3 : x ≠ .xmm3 := by rcases hx with rfl | rfl <;> decide
  have x8 : x ≠ .xmm8 := by rcases hx with rfl | rfl <;> decide
  have x9 : x ≠ .xmm9 := by rcases hx with rfl | rfl <;> decide
  have x15 : x ≠ .xmm15 := by rcases hx with rfl | rfl <;> decide
  refine wp_vop (upd_mulhrs s x x .xmm15) fun s1 u1 => ?_
  have ea1 : s1.ea m = s.ea m := by simp only [State.ea, u1.gpr]
  refine (WP.block_append_iff (M := isa) (l₁ := ([yld .xmm2 m] : List Instr))).mpr (WP.mono (yld_ok (by rw [ea1, u1.rd, u1.wr]; exact hin)) fun s2 u2 => ?_)
  refine (WP.block_append_iff (M := isa) (l₁ := cadd .xmm2 .xmm3)).mpr (WP.mono (cadd_ok (by decide) (by decide) fun e he => by
    rw [u2.other _ (by decide) e he, u1.other _ x15.symm e he, hq e he]) fun s3 ⟨u3, v3⟩ => ?_)
  refine wp_vop (upd_subw s3 x x .xmm2) fun s4 u4 => ?_
  have k4 : ∀ r, r ≠ x → r ≠ .xmm2 → r ≠ .xmm3 → ∀ e < 16, wd s4 r e = wd s r e := fun r h0 h2 h3 e he => by
    rw [u4.other r h0 e he, u3.other r (by simp [h2, h3]) e he, u2.other r h2 e he, u1.other r h0 e he]
  refine (WP.block_append_iff (M := isa) (l₁ := cadd x .xmm3)).mpr (WP.mono (cadd_ok x3 (by decide) fun e he => by
    rw [k4 _ x15.symm (by decide) (by decide) e he, hq e he]) fun s5 ⟨u5, v5⟩ => ?_)
  have k5 : ∀ r, r ≠ x → r ≠ .xmm2 → r ≠ .xmm3 → ∀ e < 16, wd s5 r e = wd s r e := fun r h0 h2 h3 e he => by
    rw [u5.other r (by simp [h0, h3]) e he, k4 r h0 h2 h3 e he]
  have v5 : ∀ e < 16, (wd s5 x e).toNat = (Spec.MlKem.decompress d (y e) - w e).val := fun e he => by
    rw [v5 e he, u4.val e he, v3 e he, u3.other x (by simp [x2, x3]) e he, u2.other x x2 e he, u2.val e he, ea1, u1.mem, u1.val e he, hq e he]
    exact sub_can (dc_ok (by omega_using [hd]) (hy e he).1 (hy e he).2) (cadd_rep (hw e he))
  refine wp_vop (upd_subw s5 .xmm3 .xmm8 x) fun s6 u6 => wp_vop (upd_subw s6 x x .xmm9) fun s7 u7 =>
    wp_vop (upd_and s7 x x .xmm3) fun s8 u8 => wp_vop (upd_sra s8 x x 15) fun s9 u9 => WP.block_nil
      ⟨((((((((u1.same.trans u2.same).trans u3).trans u4.same).trans u5).trans u6.same).trans u7.same).trans u8.same).trans u9.same).mono (by simp),
        fun e he => ?_⟩
  rw [u9.val e he, sra15, u8.val e he, u7.val e he, u7.other .xmm3 x3.symm e he, u6.val e he, u6.other x x3 e he, u6.other .xmm9 (by decide) e he,
    k5 .xmm8 x8.symm (by decide) (by decide) e he, k5 .xmm9 x9.symm (by decide) (by decide) e he, hc (.xmm8, 249) (by decide) e he,
    hc (.xmm9, 250) (by decide) e he, (b_rows e he).1, (b_rows e he).2, ← one_bit (v5 e he), BitVec.and_comm]

theorem byteMask_bit (x : BitVec 256) {t : Nat} (ht : t < 64) : ∀ n, (byteMask x n).getLsbD t = (decide (t < n) && x.getLsbD (8 * t + 7))
  | 0 => by rw [decide_eq_false (Nat.not_lt_zero _)]; exact BitVec.getLsbD_zero
  | n + 1 => by
    have ih := byteMask_bit x ht n
    have e : byteMask x (n + 1) = if x.getLsbD (8 * n + 7) then byteMask x n ||| BitVec.twoPow 64 n else byteMask x n := by
      rw [byteMask, List.range_succ, List.foldl_append]; rfl
    rw [e]
    by_cases hn : t = n
    · subst hn
      rw [decide_eq_true (Nat.lt_succ_self t), Bool.true_and]
      rw [decide_eq_false (Nat.lt_irrefl t), Bool.false_and] at ih
      cases h : x.getLsbD (8 * t + 7)
      · exact ih
      · rw [ifp rfl, BitVec.getLsbD_or, ih, BitVec.getLsbD_twoPow]; simp [ht]
    · rw [decide_eq_decide.mpr (show t < n + 1 ↔ t < n by omega_using [hn]), ← ih]
      split
      · rw [BitVec.getLsbD_or, BitVec.getLsbD_twoPow]; simp [show n ≠ t from Ne.symm hn]
      · rfl

theorem sat_flag (b : Bool) : (satSignedByte (flag b)).getLsbD 7 = b := by cases b <;> decide

theorem bit_packsswb (x y : BitVec 128) {i : Nat} (hi : i < 16) :
    (XBinOp.packsswb.eval x y).getLsbD (8 * i + 7) = (if i < 8 then satSignedByte (word x i) else satSignedByte (word y (i - 8))).getLsbD 7 :=
  getLsbD_ofBytes (fun i => if i < 8 then satSignedByte (word x i) else satSignedByte (word y (i - 8))) hi (by decide)

/-- The bits of 32 words, all ones or all zeros. -/
theorem pack_ok {s : State} {b : Nat → Bool} (h0 : ∀ e < 16, wd s .xmm0 e = flag (b e)) (h1 : ∀ e < 16, wd s .xmm1 e = flag (b (16 + e))) :
    WP isa (.block [Y.yb .vpacksswb .xmm0 .xmm0 .xmm1, yperm .xmm0 .xmm0 0xD8, .vpmovmskb .l256 .rax .xmm0]) s fun s' =>
      ∃ s1 v, Same [.xmm0] s s1 ∧ One .rax v s1 s' ∧ ∀ t < 32, v.getLsbD t = b t := by
  have u1 := (WUpd.setV s .xmm0 fun l => XBinOp.packsswb.eval (s.lane .xmm0 l) (s.lane .xmm1 l)).same
  have b1 : ∀ l < 2, ∀ i < 16, bt ((VOp.vbin .vpacksswb .l256 .xmm0 .xmm0 .xmm1).exec s) .xmm0 l (8 * i + 7) =
      b (if i < 8 then 8 * l + i else 16 + (8 * l + (i - 8))) := fun l hl i hi => by
    refine (bt_setV s .xmm0 (fun l => XBinOp.packsswb.eval (s.lane .xmm0 l) (s.lane .xmm1 l)) _ hl).trans ?_
    rw [bit_packsswb _ _ hi]
    split
    · rename_i h
      rw [wd_lane _ _ h, h0 _ (by omega_using [hl, h]), sat_flag]
    · rename_i h
      rw [wd_lane _ _ (by omega_using [hi]), h1 _ (by omega_using [hl, h, hi]), sat_flag]
  refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  change Same _ _ ((VOp.vbin .vpacksswb .l256 .xmm0 .xmm0 .xmm1).exec s) at u1
  change WP isa _ ((VOp.vbin .vpacksswb .l256 .xmm0 .xmm0 .xmm1).exec s) _
  generalize (VOp.vbin .vpacksswb .l256 .xmm0 .xmm0 .xmm1).exec s = s1 at u1 b1 ⊢
  have u2 := (step_same (o := .vpermq .xmm0 .xmm0 0xD8) rfl s1).1
  have b2 : ∀ t < 32, bt ((VOp.vpermq .xmm0 .xmm0 0xD8).exec s1) .xmm0 (t / 16) (8 * (t % 16) + 7) = b t := fun t ht => by
    have k := src_ok (C := []) (s := s1) (fun _ h => absurd h List.not_mem_nil) (.vpermq .xmm0 .xmm0 0xD8) (d' := .xmm0) rfl (l := t / 16)
      (m := 8 * (t % 16) + 7) (by omega_using [ht]) (by omega_using [])
    refine k.2.2.trans ?_
    have hj : 2 * (t / 16) + (8 * (t % 16) + 7) / 64 = t / 8 := by omega_using []
    simp only [hj]
    rcases (by omega_using [ht] : t / 8 = 0 ∨ t / 8 = 1 ∨ t / 8 = 2 ∨ t / 8 = 3) with h | h | h | h <;> rw [h]
    · rw [show BitVec.toNat (0xD8 : BitVec 8) / 4 ^ 0 % 4 = 0 by decide]
      have a := b1 0 (by decide) t (by omega_using [h])
      rw [ifp (by omega_using [h]), Nat.mul_zero, Nat.zero_add] at a
      rw [← a]
      exact congrArg (bt s1 .xmm0 0) (by omega_using [h])
    · rw [show BitVec.toNat (0xD8 : BitVec 8) / 4 ^ 1 % 4 = 2 by decide]
      have a := b1 1 (by decide) (t - 8) (by omega_using [h])
      rw [ifp (by omega_using [h]), show 8 * 1 + (t - 8) = t by omega_using [h]] at a
      rw [← a]
      exact congrArg (bt s1 .xmm0 1) (by omega_using [h])
    · rw [show BitVec.toNat (0xD8 : BitVec 8) / 4 ^ 2 % 4 = 1 by decide]
      have a := b1 0 (by decide) (t - 8) (by omega_using [h])
      rw [ifn (by omega_using [h]), show 16 + (8 * 0 + (t - 8 - 8)) = t by omega_using [h]] at a
      rw [← a]
      exact congrArg (bt s1 .xmm0 0) (by omega_using [h])
    · rw [show BitVec.toNat (0xD8 : BitVec 8) / 4 ^ 3 % 4 = 3 by decide]
      have a := b1 1 (by decide) (t - 16) (by omega_using [h, ht])
      rw [ifn (by omega_using [h]), show 16 + (8 * 1 + (t - 16 - 8)) = t by omega_using [h]] at a
      rw [← a]
      exact congrArg (bt s1 .xmm0 1) (by omega_using [h])
  refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  change WP isa _ ((VOp.vpermq .xmm0 .xmm0 0xD8).exec s1) _
  generalize (VOp.vpermq .xmm0 .xmm0 0xD8).exec s1 = s2 at u2 b2 ⊢
  refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil ⟨s2, _, (u1.trans u2).mono (by decide), Z.one_of .., fun t ht => ?_⟩⟩
  rw [byteMask_bit _ (by omega_using [ht]), decide_eq_true ht, Bool.true_and, ← b2 t ht, ← bit_ymm _ _ (by omega_using [ht]) (by omega_using [])]
  exact congrArg _ (by omega_using [])

/-- The constants of `mStep`. -/
def mAll (d : Nat) : List (XReg × Nat) := mCs d ++ bCs

theorem mRows_ok {d : Nat} (hd : d = 4 ∨ d = 5) {s : State} (h9 : s.gpr .r9 = s.syms yTbl) :
    WP isa (.block (mRows d)) s fun s' => Same [.xmm5, .xmm6, .xmm7, .xmm8, .xmm9] s s' ∧ Consts (mAll d) s' := by
  rcases hd with rfl | rfl
  · exact rows_set (mAll 4) (by decide) (by decide) h9
  · exact rows_set (mAll 5) (by decide) (by decide) h9

theorem mAll_xmm {d : Nat} : ∀ p ∈ mAll d, p.1 ∉ [XReg.xmm0, .xmm1, .xmm2, .xmm3, .xmm15] := by
  have h : (∀ p ∈ mAll 4, p.1 ∉ [XReg.xmm0, .xmm1, .xmm2, .xmm3, .xmm15]) ∧ ∀ p ∈ mAll 5, p.1 ∉ [XReg.xmm0, .xmm1, .xmm2, .xmm3, .xmm15] := by decide
  by_cases h4 : d = 4
  · subst h4; exact h.1
  · rw [show mAll d = mAll 5 by simp only [mAll, mCs, ifn h4, ifn (show ¬ 5 = 4 by decide)]]; exact h.2

/-- The registers of `mStep`. -/
abbrev mTmp : List XReg := [.xmm0, .xmm1, .xmm2, .xmm3]

theorem mTmp_sub : ∀ r ∈ mTmp ++ [XReg.xmm0], r ∈ [XReg.xmm0, .xmm1, .xmm2, .xmm3, .xmm15] := by decide

/-- 16 bits of `m`, from the coefficients of `v'` at `mv`, and of `w` at `mw`. -/
theorem mHalf_ok {d k t N : Nat} (hd : d = 4 ∨ d = 5) {x : XReg} (hx : x = .xmm0 ∨ x = .xmm1) {ops : List VOp} {ds : List XReg} (hds : ops.mapM dest = some ds)
    (hdx : ∀ r ∈ ds, r = x) (hw : words (trace (mCs d) (ini16 x) ops.reverse) x (fun _ => 0) (fun e => t + d * e) d (15 - d) = true)
    {B : List Byte} {P : Addr} {mv mw : MemOp} {s : State} (hc : Consts (mAll d) s) (hq : ∀ e < 16, wd s .xmm15 e = 3329#16)
    (hv : s.ea mv = P + BitVec.ofNat 64 k) (hB : bytesAt s.mem P N = B) (hk : k + 16 ≤ N) (ht : t + d * 16 ≤ 128)
    (hin : InRegions (s.rd ++ s.wr) (s.ea mv) 16) {w : Nat → Zq} (hin' : InRegions (s.rd ++ s.wr) (s.ea mw) 32)
    (hF : ∀ e < 16, Rep 1 (wordAt s.mem (s.ea mw) e) (w e)) :
    WP isa (.block (([.vbroadcasti128 x mv] : List Instr) ++ ops.map .vop ++ mRest x mw)) s fun s' => Same [x, .xmm2, .xmm3] s s' ∧
      ∀ e < 16, wd s' x e = flag (decide (Spec.MlKem.compress 1 (Spec.MlKem.decompress d (num B / 2 ^ (8 * k + t + d * e) % 2 ^ d) - w e) = 1)) := by
  have hl := ybc_has (d := x) hin
  rw [hv] at hl
  have hxm : x ∈ [XReg.xmm0, .xmm1, .xmm2, .xmm3, .xmm15] := by rcases hx with rfl | rfl <;> decide
  have hsub : ∀ r ∈ x :: ds, r = x := fun r hr => (List.mem_cons.mp hr).elim id (hdx r)
  refine WP.block_append_iff.mpr (WP.mono (flds_ok hl hds (fun p hp h => mAll_xmm p (List.mem_append_left _ hp) (by rw [hsub _ h]; exact hxm))
    (hc.mono fun p h => List.mem_append_left _ h) hw (by omega_using [hd])) fun s1 ⟨h1, v1⟩ => ?_)
  have h1 : Same [x] s s1 := h1.mono fun r hr => by rw [hsub r hr]; exact List.mem_singleton_self _
  have ew : s1.ea mw = s.ea mw := by simp only [State.ea, h1.gpr]
  refine WP.mono (mRest_ok hd hx (y := fun e => num B / 2 ^ (8 * k + t + d * e) % 2 ^ d) (w := w)
    ((hc.mono fun p h => List.mem_append_right _ h).same h1 (by rcases hx with rfl | rfl <;> decide))
    (fun e he => by rw [h1.other _ (by rcases hx with rfl | rfl <;> decide) e he, hq e he]) (fun e he => ⟨Nat.mod_lt _ (Nat.two_pow_pos _), ?_⟩)
    (by rw [ew, h1.rd, h1.wr]; exact hin') (by rw [ew, h1.mem]; exact hF)) fun s2 ⟨h2, v2⟩ => ⟨(h1.trans h2).mono (by simp), v2⟩
  have : t + d * e + d ≤ 16 * 8 := by
    have : d * (e + 1) ≤ d * 16 := Nat.mul_le_mul_left _ he
    rw [Nat.mul_succ] at this; omega_using [this, ht]
  rw [v1 e he, field_num (n := 8) hk this, hB, Nat.add_assoc]

/-- After `i` groups of `m`, from `σ`, where `w` is done. -/
structure MI (L : Kem) (s₀ σ : State) (i : Nat) (s : State) : Prop where
  keep : Keep dcRegs s₀ s
  frame : Frame [⟨s₀.gpr .rdi, 32⟩] σ.mem s.mem
  c : Consts (mAll L.dv) s
  q : ∀ e < 16, wd s .xmm15 e = 3329#16
  rdi : s.gpr .rdi = wP L s₀ + BitVec.ofNat 64 (64 * i)
  r10 : s.gpr .r10 = s₀.gpr .rdi + BitVec.ofNat 64 (4 * i)
  r11 : s.gpr .r11 = s₀.gpr .rdx + BitVec.ofNat 64 (32 * L.du * L.k + 4 * L.dv * i)
  done : ∀ i' < i, ∀ t < 32, (s.mem.readW (s₀.gpr .rdi + BitVec.ofNat 64 (4 * i')) 32).getLsbD t = mB L s₀ (32 * i' + t)

theorem MI.rcx {L : Kem} {s₀ σ : State} {i : Nat} {v : BitVec 64} {s s' : State} (o : One .rcx v s s') (h : MI L s₀ σ i s) : MI L s₀ σ i s' where
  keep := (h.keep.trans o.keep).mono (by decide)
  frame := by rw [o.mem]; exact h.frame
  c := h.c.one o
  q := fun e he => (One.wd o _ e he).trans (h.q e he)
  rdi := by rw [o.keep.gpr (by decide)]; exact h.rdi
  r10 := by rw [o.keep.gpr (by decide)]; exact h.r10
  r11 := by rw [o.keep.gpr (by decide)]; exact h.r11
  done := by rw [o.mem]; exact h.done

theorem st32_ok {s : State} {a : Addr} (ha : s.gpr .r10 = a) (h : InRegions s.wr a 4) :
    WP isa (.block [.store32 (at_ .r10 0) .rax]) s fun s' => Same [] s { s' with mem := s.mem } ∧ s'.mem = s.mem.writeW a ((s.gpr .rax).setWidth 32) := by
  have e : s.ea (at_ .r10 0) = a := by rw [ea_at, add_ofNat_zero, ha]
  exact WP.block_cons_iff.mpr ⟨{ s with mem := s.mem.writeW a ((s.gpr .rax).setWidth 32) }, by simp only [exec, State.store32, e]; rw [ifp h], WP.block_nil ⟨Same.refl _ _, rfl⟩⟩

theorem same0 {s s' : State} {m : Mem} (e : Same [] s { s' with mem := m }) :
    s'.gpr = s.gpr ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ ∀ r, ∀ i < 16, wd s' r i = wd s r i :=
  ⟨e.gpr, e.rd, e.wr, fun r i hi => e.other r List.not_mem_nil i hi⟩

section
variable {L : Kem} {s₀ : State} (hp : (kpkeDecK L).pre s₀) (W : PS L)
include hp W

/-- The two halves of `mStep`. -/
theorem mBoth_ok {σ : State} (hf : Frame [⟨cxP s₀, L.zl⟩] s₀.mem σ.mem)
    (hw : ∀ i < 256, Rep 1 (wordAt σ.mem (wP L s₀) i) (VG.Spec.MlKem.nttInv (wH L s₀))[i]!) {i : Nat} (hi : i < 8) {s : State}
    (h : MI L s₀ σ i s) :
    WP isa (.block (([.vbroadcasti128 .xmm0 (at_ .r11 0)] : List Instr) ++ (vOps .xmm0).map .vop ++ mRest .xmm0 (at_ .rdi 0) ++
      (([.vbroadcasti128 .xmm1 (at_ .r11 (4 * L.dv - 16))] : List Instr) ++
        (VOp.vshift .psrldq .l256 .xmm1 .xmm1 (BitVec.ofNat 8 (16 - 2 * L.dv)) :: vOps .xmm1).map .vop ++ mRest .xmm1 (at_ .rdi 32)))) s fun s' =>
      Same mTmp s s' ∧ (∀ e < 16, wd s' .xmm0 e = flag (mB L s₀ (32 * i + e))) ∧ ∀ e < 16, wd s' .xmm1 e = flag (mB L s₀ (32 * i + (16 + e))) := by
  obtain ⟨hct0, hct, hct', hk, hdu, hdv, _⟩ := W.ct
  have hdk : 960 ≤ 32 * L.du * L.k ∧ 32 * L.du * L.k ≤ 1408 := by
    rcases W.1 with ⟨a, b, _⟩ | ⟨a, b, _⟩ <;> rw [a, b] <;> decide
  obtain ⟨hrd, hwr, dm1, dm2, dm3, _⟩ := id hp
  have hB : bytesAt s.mem (s₀.gpr .rdx) L.ctLen = ctB L s₀ := by
    rw [bytesAt_frame h.frame (fun r hr => by rw [List.mem_singleton.mp hr]; exact dm2.symm) (by omega_using [hct']),
      ct_frame hp W hf fun r hr => by rw [List.mem_singleton.mp hr]; exact fun _ h => h]
  have hsw : Region.Sub (pR (wP L s₀)) ⟨cxP s₀, L.zl⟩ := Offset.sub_base _ (by omega_using [hk])
  have hF : ∀ e < 32, Rep 1 (wordAt s.mem (s.gpr .rdi) e) (VG.Spec.MlKem.nttInv (wH L s₀))[32 * i + e]! := fun e he => by
    rw [h.rdi, show 64 * i = 2 * (32 * i) by omega_using [], wordAt_off,
      wordAt_frame h.frame (fun r hr => by rw [List.mem_singleton.mp hr]; exact (dm3.sub_right hsw).symm) (by omega_using [hi, he])]
    exact hw _ (by omega_using [hi, he])
  have hinw : ∀ o, o + 32 ≤ 64 → InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 o) 32 := fun o ho => by
    rw [h.rdi, h.keep.2.1, h.keep.2.2, hwr, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact ⟨⟨cxP s₀, L.zl⟩, by simp, Offset.contains_base _ (by omega_using [hk, hi, ho]) (by omega_using [hk, hi, ho])⟩
  have hinc : ∀ o, o + 16 ≤ L.ctLen → InRegions (s.rd ++ s.wr) (s₀.gpr .rdx + BitVec.ofNat 64 o) 16 := fun o ho => by
    rw [h.keep.2.1, hrd]
    exact ⟨⟨s₀.gpr .rdx, L.ctLen⟩, List.mem_append_left _ (by simp), Offset.contains_base _ ho (by omega_using [ho, hct'])⟩
  have hbit : ∀ e < 32, mB L s₀ (32 * i + e) = decide (Spec.MlKem.compress 1 (Spec.MlKem.decompress L.dv
      (num (ctB L s₀) / 2 ^ (8 * (32 * L.du * L.k + 4 * L.dv * i) + L.dv * e) % 2 ^ L.dv) - (VG.Spec.MlKem.nttInv (wH L s₀))[32 * i + e]!) = 1) :=
    fun e he => by
      rw [mB, mF, sub_get _ _ (by rw [n_eq]; omega_using [hi, he]), vC_get L s₀ (by omega_using [hdv]) (by omega_using [hi, he]), vC,
        show (32 * i + e) / 32 = i by omega_using [he], show (32 * i + e) % 32 = e by omega_using [he], Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have ea1 : s.ea (at_ .r11 0) = s₀.gpr .rdx + BitVec.ofNat 64 (32 * L.du * L.k + 4 * L.dv * i) := by rw [ea_at, add_ofNat_zero, h.r11]
  have w1 : words (trace (mCs L.dv) (ini16 .xmm0) (vOps .xmm0).reverse) .xmm0 (fun _ => 0) (fun e => 0 + L.dv * e) L.dv (15 - L.dv) = true := by
    simp only [Nat.zero_add]
    rcases hdv with e | e <;> rw [e]
    · exact m_bits.1.1
    · exact m_bits.2.1
  rw [WP.block_append_iff]
  refine WP.mono (mHalf_ok hdv (.inl rfl) (ops := vOps .xmm0) rfl (by decide) w1 (mw := at_ .rdi 0) (N := L.ctLen) h.c h.q ea1 hB
    (by rcases hdv with e | e <;> rw [hct0, e] <;> omega_using [hi]) (by omega_using [hdv])
    (by rw [ea1]; exact hinc _ (by rcases hdv with e | e <;> rw [hct0, e] <;> omega_using [hi]))
    (w := fun e => (VG.Spec.MlKem.nttInv (wH L s₀))[32 * i + e]!) (by rw [ea_at]; exact hinw 0 (by decide))
    (fun e he => by rw [ea_at, add_ofNat_zero]; exact hF e (by omega_using [he]))) fun s1 ⟨h1, v1⟩ => ?_
  have ea2 : s1.ea (at_ .r11 (4 * L.dv - 16)) = s₀.gpr .rdx + BitVec.ofNat 64 (32 * L.du * L.k + 4 * L.dv * i + (4 * L.dv - 16)) := by
    rw [ea_at, h1.gpr, h.r11, BitVec.add_assoc, ← BitVec.ofNat_add]
  have w2 : words (trace (mCs L.dv) (ini16 .xmm1) (VOp.vshift .psrldq .l256 .xmm1 .xmm1 (BitVec.ofNat 8 (16 - 2 * L.dv)) :: vOps .xmm1).reverse) .xmm1
      (fun _ => 0) (fun e => (128 - 16 * L.dv) + L.dv * e) L.dv (15 - L.dv) = true := by
    rcases hdv with e | e <;> rw [e]
    · exact m_bits.1.2
    · exact m_bits.2.2
  refine WP.mono (mHalf_ok hdv (.inr rfl) (ds := [.xmm1, .xmm1, .xmm1, .xmm1]) rfl (by decide) w2 (mw := at_ .rdi 32) (N := L.ctLen) (P := s₀.gpr .rdx) (B := ctB L s₀)
    (h.c.same (h1.mono (ds' := mTmp ++ [XReg.xmm0]) (by decide)) fun p hp hh => mAll_xmm p hp (mTmp_sub _ hh))
    (fun e he => by rw [h1.other _ (by decide) e he]; exact h.q e he) ea2 (by rw [h1.mem]; exact hB)
    (by rcases hdv with e | e <;> rw [hct0, e] <;> omega_using [hi]) (by omega_using [hdv])
    (by rw [ea2, h1.rd, h1.wr]; exact hinc _ (by rcases hdv with e | e <;> rw [hct0, e] <;> omega_using [hi]))
    (w := fun e => (VG.Spec.MlKem.nttInv (wH L s₀))[32 * i + (16 + e)]!) (by rw [ea_at, h1.gpr, h1.rd, h1.wr]; exact hinw 32 (by decide))
    (fun e he => by rw [ea_at, h1.gpr, h1.mem, show 32 = 2 * 16 from rfl, wordAt_off]; exact hF (16 + e) (by omega_using [he])))
    fun s2 ⟨h2, v2⟩ => ⟨(h1.trans h2).mono (by decide), fun e he => ?_, fun e he => ?_⟩
  · rw [h2.other _ (by decide) e he, v1 e he, hbit e (by omega_using [he]), Nat.add_zero]
  · rw [v2 e he, hbit (16 + e) (by omega_using [he]), show 8 * (32 * L.du * L.k + 4 * L.dv * i + (4 * L.dv - 16)) + (128 - 16 * L.dv) + L.dv * e =
      8 * (32 * L.du * L.k + 4 * L.dv * i) + L.dv * (16 + e) by rw [Nat.mul_add L.dv]; omega_using [hdv]]

theorem m_step {σ : State} (hf : Frame [⟨cxP s₀, L.zl⟩] s₀.mem σ.mem)
    (hw : ∀ i < 256, Rep 1 (wordAt σ.mem (wP L s₀) i) (VG.Spec.MlKem.nttInv (wH L s₀))[i]!) {i : Nat} (hi : i < 8) {s : State}
    (h : MI L s₀ σ i s) : WP isa (.block (mStep L.dv)) s fun s' => MI L s₀ σ (i + 1) s' ∧ s'.gpr .rcx = s.gpr .rcx := by
  obtain ⟨_, _, _, _, _, hdv, _⟩ := W.ct
  rw [show mStep L.dv = (([.vbroadcasti128 .xmm0 (at_ .r11 0)] : List Instr) ++ (vOps .xmm0).map .vop ++ mRest .xmm0 (at_ .rdi 0) ++
      (([.vbroadcasti128 .xmm1 (at_ .r11 (4 * L.dv - 16))] : List Instr) ++
        (VOp.vshift .psrldq .l256 .xmm1 .xmm1 (BitVec.ofNat 8 (16 - 2 * L.dv)) :: vOps .xmm1).map .vop ++ mRest .xmm1 (at_ .rdi 32))) ++
      (([Y.yb .vpacksswb .xmm0 .xmm0 .xmm1, yperm .xmm0 .xmm0 0xD8, .vpmovmskb .l256 .rax .xmm0] : List Instr) ++
      (([.store32 (at_ .r10 0) .rax] : List Instr) ++
        (([.alu .add .r11 (.imm (BitVec.ofNat 32 (4 * L.dv))), .alu .add .rdi (.imm 64)] : List Instr) ++
          ([.alu .add .r10 (.imm 4)] : List Instr)))) from rfl, WP.block_append_iff]
  refine WP.mono (mBoth_ok hp W hf hw hi h) fun s1 ⟨h1, a1, b1⟩ => WP.block_append_iff.mpr ?_
  refine WP.mono (pack_ok (b := fun t => mB L s₀ (32 * i + t)) a1 b1) fun s2 ⟨s1', v, h1', o2, hx⟩ => ?_
  have h1 := h1.trans h1'
  have k2 : Keep [.rax] s s2 := (show Keep [] s s1' from ⟨fun r _ => by rw [h1.gpr], h1.rd, h1.wr⟩).trans o2.keep
  have hm : (⟨s₀.gpr .rdi, 32⟩ : Region).Contains (s₀.gpr .rdi + BitVec.ofNat 64 (4 * i)) 4 := Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])
  rw [WP.block_append_iff]
  refine WP.mono (st32_ok (a := s₀.gpr .rdi + BitVec.ofNat 64 (4 * i)) (by rw [k2.gpr (by decide), h.r10]) (by
    rw [k2.2.2, h.keep.2.2, hp.2.1]; exact ⟨_, List.mem_cons_self .., hm⟩)) fun s3 ⟨e3, m3⟩ => ?_
  obtain ⟨g3, r3, w3, x3⟩ := same0 e3
  rw [o2.val, o2.mem, h1.mem] at m3
  have k3 : Keep [.rax] s s3 := ⟨fun r hr => by rw [g3]; exact k2.gpr hr, r3.trans k2.2.1, w3.trans k2.2.2⟩
  have z3 : ∀ r, r ∉ mTmp ++ [XReg.xmm0] → ∀ e < 16, wd s3 r e = wd s r e := fun r hr e he => by
    rw [x3 r e he, One.wd o2 r e he, h1.other r hr e he]
  have c3 : Consts (mAll L.dv) s3 := fun p hp e he => (z3 _ (fun hh => mAll_xmm p hp (mTmp_sub _ hh)) e he).trans (h.c p hp e he)
  have q3 : ∀ e < 16, wd s3 .xmm15 e = 3329#16 := fun e he => (z3 _ (by decide) e he).trans (h.q e he)
  rw [WP.block_append_iff]
  refine WP.mono (add2_ok s3 .r11 .rdi (c := 4 * L.dv) (c' := 64) (by omega_using [hdv]) (by decide)) fun s5 ⟨s4, o4, o5⟩ =>
    WP.mono (add_ok s5 .r10 (c := 4) (by decide)) fun s6 o6 => ⟨?_, by
      rw [o6.keep.gpr (by decide), o5.keep.gpr (by decide), o4.keep.gpr (by decide), k3.gpr (by decide)]⟩
  have m6 : s6.mem = s3.mem := by rw [o6.mem, o5.mem, o4.mem]
  exact {
    keep := ((((h.keep.trans k3).trans o4.keep).trans o5.keep).trans o6.keep).mono (by decide)
    frame := by rw [m6, m3]; exact h.frame.writeW (List.mem_singleton_self _) _ hm
    c := ((c3.one o4).one o5).one o6
    q := fun e he => by rw [One.wd o6 _ e he, One.wd o5 _ e he, One.wd o4 _ e he]; exact q3 e he
    rdi := by rw [o6.keep.gpr (by decide), o5.val, o4.keep.gpr (by decide), k3.gpr (by decide), h.rdi]; exact ptr_step ..
    r10 := by rw [o6.val, o5.keep.gpr (by decide), o4.keep.gpr (by decide), k3.gpr (by decide), h.r10]; exact ptr_step ..
    r11 := by
      rw [o6.keep.gpr (by decide), o5.keep.gpr (by decide), o4.val, k3.gpr (by decide), h.r11, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc, ← Nat.mul_succ]
    done := fun i' hi' t ht => by
      rw [m6, m3]
      by_cases e : i' = i
      · subst e; rw [Mem.readW_writeW_self32, BitVec.getLsbD_setWidth, decide_eq_true ht, Bool.true_and]; exact hx t ht
      · rw [Mem.readW_writeW_sep (Offset.sep _ (by omega_using [hi', e]) (by omega_using [hi', hi]) (by omega_using [hi])) (by decide)]
        exact h.done i' (by omega_using [hi', e]) t ht }

omit hp W in
theorem q_row : ∀ e < 16, rowW 0 e = 3329#16 := by decide +kernel

omit hp in
theorem u_start : WP isa (.block (([.leaSym .r9 yTbl, yrow .xmm15 0, .mov .r8 (.reg .rcx), .alu .add .r8 (.imm 2048)] : List Instr) ++ uRows L.du)) s₀ (UI L s₀ 0) := by
  obtain ⟨_, _, _, _, hd, _, _⟩ := W.ct
  refine WP.block_append_iff.mpr (WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩)
  have o1 : One .r9 (s₀.syms yTbl) s₀ (s₀.setReg .r9 (s₀.syms yTbl)) := Z.one_of ..
  generalize s₀.setReg .r9 (s₀.syms yTbl) = s1 at o1
  have hu : ∀ {s : State}, s.gpr .r9 = s.syms yTbl →
      WP isa (.block (uRows L.du)) s fun s' => Same [.xmm3, .xmm4, .xmm5, .xmm6, .xmm7] s s' ∧ Consts (uCs L.du) s' := fun h9 => by
    rcases hd with e | e <;> rw [e]
    · exact WP.mono (rows_set (uCs 10) (by decide) (by decide) h9) fun s' ⟨a, b⟩ => ⟨a.mono (by decide), b⟩
    · exact WP.mono (rows_set (uCs 11) (by decide) (by decide) h9) fun s' ⟨a, b⟩ => ⟨a.mono (by decide), b⟩
  refine (WP.block_append_iff (M := isa) (l₁ := ([yrow .xmm15 0] : List Instr))).mpr
    (WP.mono (yrow_ok (by decide) (by rw [o1.val, o1.syms])) fun s2 u2 =>
      (WP.block_append_iff (M := isa) (l₁ := ([.mov .r8 (.reg .rcx)] : List Instr))).mpr (WP.mono (mov_ok s2 .r8 .rcx) fun s3 o3 =>
        WP.mono (add_ok s3 .r8 (c := 2048) (by decide)) fun s4 o4 => WP.mono (hu ?_) fun s5 ⟨u5, c5⟩ => ?_))
  · rw [o4.keep.gpr (by decide), o3.keep.gpr (by decide), u2.gpr, o1.val, o4.syms, o3.syms, u2.syms, o1.syms]
  have g : ∀ r, r ≠ .r9 → r ≠ .r8 → s5.gpr r = s₀.gpr r := fun r h9 h8 => by
    rw [u5.gpr, o4.keep.gpr (by simpa using h8), o3.keep.gpr (by simpa using h8), u2.gpr, o1.keep.gpr (by simpa using h9)]
  exact {
    keep := ⟨fun r hr => g r (by rintro rfl; exact hr (by decide)) (by rintro rfl; exact hr (by decide)), by
      rw [u5.rd, o4.keep.2.1, o3.keep.2.1, u2.rd, o1.keep.2.1], by rw [u5.wr, o4.keep.2.2, o3.keep.2.2, u2.wr, o1.keep.2.2]⟩
    frame := by rw [u5.mem, o4.mem, o3.mem, u2.mem, o1.mem]; exact Frame.refl _ _
    r9 := by rw [u5.gpr, o4.keep.gpr (by decide), o3.keep.gpr (by decide), u2.gpr, o1.val, u5.syms, o4.syms, o3.syms, u2.syms, o1.syms]
    q := fun e he => by rw [u5.other _ (by decide) e he, One.wd o4 _ e he, One.wd o3 _ e he, u2.val e he]; exact q_row e he
    c := c5
    r8 := by rw [u5.gpr, o4.val, o3.val, u2.gpr, o1.keep.gpr (by decide)]
    rdi := g _ (by decide) (by decide)
    rdx := by rw [g _ (by decide) (by decide), Nat.mul_zero, add_ofNat_zero]
    rcx := by rw [g _ (by decide) (by decide), Nat.mul_zero, add_ofNat_zero]
    done := fun _ h => absurd h (Nat.not_lt_zero _) }

theorem wp_dec : WP isa (decrypt L.k L.du L.dv) s₀ fun s' => gprPreserved s₀ s' ∧ (kpkeDecK L).post s₀ s' := by
  obtain ⟨_, _, _, hk, hdu, hdv, _⟩ := W.ct
  refine WP.seq (WP.mono (u_start W) fun s1 h1 => ?_)
  refine WP.seq (WP.mono (r10Loop_ok (by omega_using [hk]) (by omega_using [hk]) (UI L s₀) (fun _ _ _ _ o h => h.r10 o)
    (fun i hi s h => u_step hp W hi h) h1) fun s2 h2 => ?_)
  refine WP.seq ((WP.block_append_iff (M := isa) (l₁ := ([.alu .sub .rcx (.imm (BitVec.ofNat 32 (512 * L.k)))] : List Instr))).mpr
    (WP.mono (sub_ok s2 .rcx (c := 512 * L.k) (by omega_using [hk])) fun s3 o3 =>
      (WP.block_append_iff (M := isa) (l₁ := ([.mov .r11 (.reg .r8)] : List Instr))).mpr (WP.mono (mov_ok s3 .r11 .r8) fun s4 o4 => ?_)))
  have b4 := (h2.toBase.one o3 (by decide) (by decide)).one o4 (by decide) (by decide)
  refine WP.mono (rows_set gCs (by decide) (by decide) b4.r9) fun s4' ⟨u4, c4⟩ => ?_
  have h4 : TI L s₀ 0 s4' := {
    toBase := b4.same u4 (by decide)
    c := c4
    r8 := by rw [u4.gpr, o4.keep.gpr (by decide), o3.keep.gpr (by decide)]; exact h2.r8
    rdi := by rw [u4.gpr, o4.keep.gpr (by decide), o3.keep.gpr (by decide)]; exact h2.rdi
    rdx := by rw [u4.gpr, o4.keep.gpr (by decide), o3.keep.gpr (by decide), h2.rdx, ← Nat.mul_assoc, Nat.mul_right_comm 2 L.du 16]
    rcx := by rw [u4.gpr, o4.keep.gpr (by decide), o3.val, h2.rcx, ← Nat.mul_assoc, Nat.mul_zero, add_ofNat_zero]; exact BitVec.add_sub_cancel ..
    r11 := by rw [u4.gpr, o4.val, o3.keep.gpr (by decide)]; exact h2.r8
    words := fun n hn => by rw [u4.mem, o4.mem, o3.mem]; exact h2.done n (by omega_using [hn])
    fac := fun _ h => absurd h (Nat.not_lt_zero _) }
  refine WP.seq (WP.mono (r10Loop_ok (by omega_using [hk]) (by omega_using [hk]) (TI L s₀) (fun _ _ _ _ o h => h.r10 o)
    (fun i hi s h => t_step hp W hi h) h4) fun s5 h5 => ?_)
  refine WP.seq (WP.block_append_iff.mpr (WP.mono (sRows_ok h5.r9) fun s6 ⟨u6, c6⟩ => ?_))
  refine (WP.block_append_iff (M := isa) (l₁ := ([.mov .r10 (.reg .rdi)] : List Instr))).mpr (WP.mono (mov_ok s6 .r10 .rdi) fun s7 o7 =>
    (WP.block_append_iff (M := isa) (l₁ := ([.mov .rdi (.reg .r11)] : List Instr))).mpr (WP.mono (mov_ok s7 .rdi .r11) fun s8 o8 =>
    (WP.block_append_iff (M := isa) (l₁ := ([.mov .r11 (.reg .rdx)] : List Instr))).mpr (WP.mono (mov_ok s8 .r11 .rdx) fun s9 o9 =>
    WP.mono (mov_ok s9 .rdx .rsi) fun s10 o10 => ?_)))
  refine WP.seq (WP.mono (row12_ok hp W ((((h5.toBase.same u6 (by decide)).one o7 (by decide) (by decide)).one o8 (by decide) (by decide)).one o9
    (by decide) (by decide) |>.one o10 (by decide) (by decide)) ((((c6.one o7).one o8).one o9).one o10) ?_ ?_ ?_ ?_ ?_ ?_) fun s11 h11 => ?_)
  · rw [o10.keep.gpr (by decide), o9.keep.gpr (by decide), o8.keep.gpr (by decide), o7.keep.gpr (by decide), u6.gpr]; exact h5.r8
  · rw [o10.keep.gpr (by decide), o9.keep.gpr (by decide), o8.val, o7.keep.gpr (by decide), u6.gpr]; exact h5.r11
  · rw [o10.val, o9.keep.gpr (by decide), o8.keep.gpr (by decide), o7.keep.gpr (by decide), u6.gpr]; exact h5.keep.gpr (by decide)
  · rw [o10.keep.gpr (by decide), o9.keep.gpr (by decide), o8.keep.gpr (by decide), o7.val, u6.gpr]; exact h5.rdi
  · rw [o10.keep.gpr (by decide), o9.val, o8.keep.gpr (by decide), o7.keep.gpr (by decide), u6.gpr]; exact h5.rdx
  · rw [o10.mem, o9.mem, o8.mem, o7.mem, u6.mem]; exact h5.fac
  have hsw : Region.Sub (wR (wP L s₀)) ⟨cxP s₀, L.zl⟩ := Offset.sub_base _ (by omega_using [hk])
  refine WP.seq (WP.mono (nttInv_ok (F := wH L s₀) h11.r9 h11.q ?_ (by rw [h11.rdi]; exact h11.words)) fun s12 ⟨K12, g12, w12⟩ => ?_)
  · rw [h11.rdi, h11.keep.2.2, hp.2.1]
    exact (cov_one (R := ⟨cxP s₀, L.zl⟩) (by simp) (Offset.contains_base _ (by omega_using [hk]) (by omega_using [hk])))
  rw [h11.rdi] at w12 K12 g12
  have b12 := h11.toBase.left K12 (by decide) (by decide) fun r hr => ⟨_, List.mem_singleton_self _, by rw [List.mem_singleton.mp hr]; exact hsw⟩
  refine WP.seq (WP.mono (mRows_ok hdv b12.r9) fun s13 ⟨u13, c13⟩ => ?_)
  have h13 : MI L s₀ s13 0 s13 := {
    keep := (b12.same u13 (by decide)).keep
    frame := Frame.refl _ _
    c := c13
    q := (b12.same u13 (by decide)).q
    rdi := by rw [u13.gpr, g12, Nat.mul_zero, add_ofNat_zero]
    r10 := by rw [u13.gpr, K12.keep.gpr (by decide), h11.r10, Nat.mul_zero, add_ofNat_zero]
    r11 := by rw [u13.gpr, K12.keep.gpr (by decide), h11.r11, Nat.mul_zero, Nat.add_zero]
    done := fun _ h => absurd h (Nat.not_lt_zero _) }
  have f13 : Frame [⟨cxP s₀, L.zl⟩] s₀.mem s13.mem := by rw [u13.mem]; exact b12.frame
  refine WP.seq (WP.mono (rcxLoop_ok (by decide) (by decide) (MI L s₀ s13) (fun _ _ _ _ o h => h.rcx o)
    (fun i hi s h => m_step hp W f13 (by rw [u13.mem]; exact w12) hi h) h13) fun s14 h14 => ?_)
  refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil ⟨⟨fun r hr => h14.keep.gpr ?_, ?_⟩, ?_⟩⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · refine Eq.trans (h14.frame.readW (r := retR s₀) (Region.contains_self _ _) (fun r hr => ?_) (by decide))
      (f13.readW (r := retR s₀) (Region.contains_self _ _) (fun r hr => ?_) (by decide))
    · rw [List.mem_singleton.mp hr]; exact hp.2.2.2.2.2.2.2.1
    · rw [List.mem_singleton.mp hr]; exact hp.2.2.2.2.2.2.2.2.2.2.1
  · change bytesAt s14.mem _ _ = _
    rw [VG.Proof.MlKem.KPke.kpkeDecrypt_eq]
    exact m_bytes h14.done

end

end VG.Proof.MlKem.X86_64.Y
