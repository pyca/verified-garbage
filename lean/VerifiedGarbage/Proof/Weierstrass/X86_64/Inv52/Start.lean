module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Pass
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.UpdMath
public import VerifiedGarbage.Proof.Mont.X86_64.Words
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Boundary
import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Lanes
import VerifiedGarbage.Proof.Framework.X86_64.Avx512

/-!
# The P-384 IFMA inversion on x86-64: the start

The start splits the modulus, the input and the constant, six words each,
into eight limbs of 52 bits (`limb`), lays out the lanes `m`, `x`, `0`,
`st` and the first matrix `-2^52`, and finds the first pass's words from the
low words of `-m` and `-x`.
-/

-- separate module: it builds in parallel with `PassInt`, which `Code` also imports.

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.Inv52

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64.Inv52

/-! ## Limbs of `n` words -/

/-- `n` words as a number. -/
def valW : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, w => valW n w + 2 ^ (64 * n) * w n

/-- Six words as a number. -/
def val6 (w : Nat → Nat) : Nat :=
  w 0 + 2 ^ 64 * (w 1 + 2 ^ 64 * (w 2 + 2 ^ 64 * (w 3 + 2 ^ 64 * (w 4 + 2 ^ 64 * w 5))))

theorem val6_valW (w : Nat → Nat) : val6 w = valW 6 w := by
  simp only [val6, valW, Nat.pow_mul]
  generalize (2 : Nat) ^ 64 = B
  ring

theorem valW_lt {w : Nat → Nat} : ∀ {n}, (∀ i, i < n → w i < 2 ^ 64) → valW n w < 2 ^ (64 * n)
  | 0, _ => by simp only [valW]; omega
  | n + 1, h => by
    have ih := valW_lt (n := n) fun i hi => h i (by omega)
    have hn := h n (by omega)
    have := Nat.mul_le_mul_left (2 ^ (64 * n)) (show w n ≤ 2 ^ 64 - 1 by omega)
    rw [valW, show 64 * (n + 1) = 64 * n + 64 by ring, Nat.pow_add]
    rw [Nat.mul_sub, Nat.mul_one] at this
    have : 2 ^ (64 * n) ≤ 2 ^ (64 * n) * 2 ^ 64 := Nat.le_mul_of_pos_right _ (by positivity)
    omega

theorem valW_congr {w w' : Nat → Nat} : ∀ {n}, (∀ i, i < n → w i = w' i) → valW n w = valW n w'
  | 0, _ => rfl
  | n + 1, h => by rw [valW, valW, valW_congr fun i hi => h i (by omega), h n (by omega)]

/-- Word `i` of the number. -/
theorem valW_digit {w : Nat → Nat} : ∀ {n}, (∀ i, i < n → w i < 2 ^ 64) → ∀ i, i < n →
    valW n w / 2 ^ (64 * i) % 2 ^ 64 = w i
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    have hl := valW_lt (n := n) fun i hi => h i (by omega)
    rw [valW]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · have e : 2 ^ (64 * n) * w n = 2 ^ (64 * i) * (2 ^ 64 * (2 ^ (64 * (n - i - 1)) * w n)) := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add,
          show 64 * i + 64 + 64 * (n - i - 1) = 64 * n by omega]
      rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
      exact valW_digit (fun i hi => h i (by omega)) i hi
    · rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hl, Nat.zero_add,
        Nat.mod_eq_of_lt (h _ (by omega))]

/-- The number from word `i` up: word `i`, then the rest. -/
theorem valW_split {w : Nat → Nat} {n : Nat} (h : ∀ i, i < n → w i < 2 ^ 64) {i : Nat} (hi : i < n) :
    valW n w / 2 ^ (64 * i) = w i + 2 ^ 64 * (valW n w / 2 ^ (64 * (i + 1))) := by
  rw [show 64 * (i + 1) = 64 * i + 64 by ring, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← valW_digit h i hi]
  exact (Nat.mod_add_div _ _).symm

theorem valW_top {w : Nat → Nat} {n : Nat} (h : ∀ i, i < n → w i < 2 ^ 64) :
    valW n w / 2 ^ (64 * n) = 0 := Nat.div_eq_of_lt (valW_lt h)

/-- Limb `j` (52 bits) of the words `w`. -/
def limbV (n : Nat) (w : Nat → BitVec 64) (j : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (valW n (fun i => (w i).toNat) / (2 ^ 52) ^ j % 2 ^ 52)

theorem limbV_toNat (n : Nat) (w : Nat → BitVec 64) (j : Nat) :
    (limbV n w j).toNat = valW n (fun i => (w i).toNat) / (2 ^ 52) ^ j % 2 ^ 52 := by
  rw [limbV, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))

theorem limbV_lt (n : Nat) (w : Nat → BitVec 64) (j : Nat) : (limbV n w j).toNat < 2 ^ 52 := by
  rw [limbV_toNat]; exact Nat.mod_lt _ (by decide)

theorem limbV_congr {n : Nat} {w w' : Nat → BitVec 64} (h : ∀ i, i < n → w i = w' i) (j : Nat) :
    limbV n w j = limbV n w' j := by
  unfold limbV; rw [valW_congr fun i hi => by rw [h i hi]]

theorem mask52_toNat (x : BitVec 64) : (x &&& 0xfffffffffffff).toNat = x.toNat % 2 ^ 52 := by
  rw [BitVec.toNat_and, show (0xfffffffffffff : BitVec 64).toNat = 2 ^ 52 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

theorem shld_toNat (a b : BitVec 64) (k : Nat) (hk : k < 64) :
    ((a <<< k) ||| (b >>> (64 - k))).toNat = 2 ^ k * (a.toNat % 2 ^ (64 - k)) + b.toNat / 2 ^ (64 - k) := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  have hb : b.toNat / 2 ^ (64 - k) < 2 ^ k := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show k + (64 - k) = 64 by omega]
    exact b.isLt
  have ha : a.toNat * 2 ^ k % 2 ^ 64 = 2 ^ k * (a.toNat % 2 ^ (64 - k)) := by
    rw [show (2 : Nat) ^ 64 = 2 ^ k * 2 ^ (64 - k) by rw [← Nat.pow_add]; congr 1; omega, Nat.mul_comm,
      Nat.mul_mod_mul_left]
  rw [ha, ← Nat.two_pow_add_eq_or_of_lt hb]

/-- Bits `[s, s + 52)` of `a + 2^64 (c + 2^64 d)`, from `a` and `c` (`P = 2^s`, `P Q = 2^64`). -/
theorem two_word_bits (a c d P Q : Nat) (hP : 0 < P) (hPQ : P * Q = 2 ^ 64) :
    (a + 2 ^ 64 * (c + 2 ^ 64 * d)) / P % 2 ^ 52 = (Q * (c % P) + a / P) % 2 ^ 52 := by
  have e1 : a + 2 ^ 64 * (c + 2 ^ 64 * d) = a + P * (Q * (c + 2 ^ 64 * d)) := by
    rw [← Nat.mul_assoc, hPQ]
  have e2 := Nat.mod_add_div c P
  have e3 : Q * (c + 2 ^ 64 * d) = Q * (c % P) + 2 ^ 52 * (2 ^ 12 * (c / P + Q * d)) := by
    calc Q * (c + 2 ^ 64 * d) = Q * (c % P + P * (c / P) + 2 ^ 64 * d) := by rw [e2]
      _ = Q * (c % P) + (P * Q) * (c / P) + 2 ^ 64 * (Q * d) := by ring
      _ = Q * (c % P) + 2 ^ 52 * (2 ^ 12 * (c / P + Q * d)) := by rw [hPQ]; ring
  rw [e1, Nat.add_mul_div_left _ _ hP, e3, ← Nat.add_assoc, Nat.add_comm (a / P), Nat.add_mul_mod_self_left]

theorem pow52_mul (j : Nat) : (2 ^ 52 : Nat) ^ j = 2 ^ (64 * (52 * j / 64)) * 2 ^ (52 * j % 64) := by
  rw [← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod]

/-- A limb across two words: `shld` of the words, masked. -/
theorem limbV_shld {n : Nat} (w : Nat → BitVec 64) {j : Nat} (hs : 52 * j % 64 ≠ 0) (hi : 52 * j / 64 + 1 < n) :
    ((w (52 * j / 64 + 1) <<< (64 - 52 * j % 64)) ||| (w (52 * j / 64) >>> (64 - (64 - 52 * j % 64))))
      &&& 0xfffffffffffff = limbV n w j := by
  apply BitVec.eq_of_toNat_eq
  have hw : ∀ i, i < n → (w i).toNat < 2 ^ 64 := fun i _ => (w i).isLt
  rw [mask52_toNat, shld_toNat _ _ _ (by omega), limbV_toNat, pow52_mul, ← Nat.div_div_eq_div_mul,
    valW_split hw (by omega : 52 * j / 64 < n), valW_split hw hi, show 64 - (64 - 52 * j % 64) = 52 * j % 64 by omega,
    two_word_bits _ _ _ (2 ^ (52 * j % 64)) (2 ^ (64 - 52 * j % 64)) (by positivity)
      (by rw [← Nat.pow_add]; congr 1; omega)]

/-- A limb in the top word: a shift. -/
theorem limbV_shr {n : Nat} (w : Nat → BitVec 64) {j : Nat} (hs : 52 * j % 64 ≠ 0) (hi : 52 * j / 64 + 1 = n) :
    (w (52 * j / 64) >>> (52 * j % 64)) &&& 0xfffffffffffff = limbV n w j := by
  apply BitVec.eq_of_toNat_eq
  have hw : ∀ i, i < n → (w i).toNat < 2 ^ 64 := fun i _ => (w i).isLt
  rw [mask52_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, limbV_toNat, pow52_mul,
    ← Nat.div_div_eq_div_mul, valW_split hw (by omega : 52 * j / 64 < n), hi, valW_top hw, Nat.mul_zero,
    Nat.add_zero]

/-- A limb at a word's start: the word, masked. -/
theorem limbV_word {n : Nat} (w : Nat → BitVec 64) {j : Nat} (hs : 52 * j % 64 = 0) (hi : 52 * j / 64 < n) :
    w (52 * j / 64) &&& 0xfffffffffffff = limbV n w j := by
  apply BitVec.eq_of_toNat_eq
  have hw : ∀ i, i < n → (w i).toNat < 2 ^ 64 := fun i _ => (w i).isLt
  rw [mask52_toNat, limbV_toNat, pow52_mul, hs, Nat.pow_zero, Nat.mul_one, valW_split hw hi,
    show (2 : Nat) ^ 64 = 2 ^ 52 * 2 ^ 12 by norm_num, Nat.mul_assoc, Nat.add_mul_mod_self_left]

/-- The limbs of a number below `2^(52 L)` are its number. -/
theorem valB_limbs (B : Nat) (f : Nat → Int) (hf : ∀ L, LIn.valN (L + 1) f = LIn.valN L f + (B : Int) ^ L * f L)
    (N : Nat) (hfN : ∀ j, f j = ((N / B ^ j % B : Nat) : Int)) :
    ∀ L, LIn.valN L f = ((N % B ^ L : Nat) : Int)
  | 0 => by simp only [LIn.valN, pow_zero, Nat.mod_one, Nat.cast_zero]
  | L + 1 => by
    rw [hf, valB_limbs B f hf N hfN L, hfN, pow_succ, Nat.mod_mul]
    push_cast; ring

theorem valN_limbs (N : Nat) (L : Nat) : LIn.valN L (fun j => ((N / (2 ^ 52) ^ j % 2 ^ 52 : Nat) : Int)) =
    ((N % (2 ^ 52) ^ L : Nat) : Int) :=
  valB_limbs (2 ^ 52) (fun j => ((N / (2 ^ 52) ^ j % 2 ^ 52 : Nat) : Int)) (fun L => by
    rw [show (((2 ^ 52 : Nat)) : Int) = 2 ^ 52 by norm_num]; rfl) N (fun _ => rfl) L

theorem valN_top (L : Nat) (hL : 1 ≤ L) (f : Nat → Int) (c : Int) :
    LIn.valN L (fun j => f j + if j = L - 1 then c else 0) = LIn.valN L f + (2 ^ 52) ^ (L - 1) * c := by
  obtain ⟨T, rfl⟩ : ∃ T, L = T + 1 := ⟨L - 1, by omega⟩
  rw [LIn.valN_add, Nat.add_sub_cancel]
  congr 1
  rw [show LIn.valN (T + 1) (fun j => if j = T then c else 0) =
    LIn.valN T (fun j => if j = T then c else 0) + (2 ^ 52) ^ T * (if T = T then c else 0) from rfl,
    LIn.valN_congr (g := fun j => 0 * c) fun j hj => by simp only [show j ≠ T by omega, ↓reduceIte, zero_mul],
    LIn.valN_smul]
  simp only [↓reduceIte]
  ring

/-- The `L` limbs of `n` words below `2^(52 L)`, the top one biased by `2^51`, are their number. -/
theorem limbV_val (n L : Nat) (hL : 1 ≤ L) (w : Nat → BitVec 64)
    (hN : valW n (fun i => (w i).toNat) < (2 ^ 52) ^ L) :
    LIn.valN L (fun j => ((limbV n w j).toNat : Int) + if j = L - 1 then 2 ^ 51 else 0) - Bias L =
      (valW n (fun i => (w i).toNat) : Int) := by
  rw [valN_top L hL, LIn.valN_congr fun j _ => by rw [limbV_toNat], valN_limbs, Nat.mod_eq_of_lt hN]
  unfold Bias; ring

/-! ## The working space and the frame -/

/-- A word of the working space. -/
abbrev wd (m : Mem) (base : Addr) (d : Nat) : BitVec 64 := VG.Proof.Mont.word m base d

theorem ea_wsm (C : Cfg) (s : State) (o : Nat) :
    s.ea (wsm C o) = s.gpr .rdi + BitVec.ofInt 64 ((o : Int) - (C.fb : Int)) := by
  simp only [State.ea, wsm]

/-- `rdi` at the working area: word `o` of the working space. -/
theorem wsa (base : Addr) (f o : Nat) :
    base + BitVec.ofNat 64 f + BitVec.ofInt 64 ((o : Int) - (f : Int)) = base + BitVec.ofNat 64 o := by
  have h1 : (BitVec.ofNat 64 f : BitVec 64) = BitVec.ofInt 64 (f : Int) := by simp
  have h2 : (BitVec.ofNat 64 o : BitVec 64) = BitVec.ofInt 64 (o : Int) := by simp
  rw [BitVec.add_assoc, h1, h2, ← BitVec.ofInt_add]
  congr 2; omega

/-- The working space at `base` (`Z` bytes, writable), `rdi` at its working area `fb`. -/
structure WS (C : Cfg) (s : State) (base : Addr) (Z : Nat) : Prop where
  rdi : s.gpr .rdi = base + BitVec.ofNat 64 C.fb
  wr : VG.Proof.Mont.X86_64.Begins s.wr base Z
  nowrap : base.toNat + Z ≤ 2 ^ 64
  fbZ : C.fb + FRAME ≤ Z

theorem WS.frame {C : Cfg} {s : State} {base : Addr} {Z : Nat} (hs : WS C s base Z) : FrameOk s := by
  have hn := hs.nowrap
  have hf := hs.fbZ
  simp only [FRAME_eq] at hf
  obtain ⟨n, h1, h2⟩ := hs.wr
  have hd : (s.gpr .rdi - base).toNat = C.fb := by
    rw [hs.rdi, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨_, h2, ?_, ?_⟩ <;> simp only [Region.Contains, hd, FRAME_eq] <;> omega

theorem ws_rw {C : Cfg} {s : State} {base : Addr} {Z : Nat} (hs : WS C s base Z) {o : Nat}
    (ho : o + 8 ≤ Z) : InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofInt 64 ((o : Int) - (C.fb : Int))) 8 := by
  rw [hs.rdi, wsa]
  exact (hs.wr.append _).inRegions (Offset.contains_base base ho (by have := hs.nowrap; omega))

/-- A word of the working space read through `rdi`. -/
theorem wsv {C : Cfg} {s : State} {base : Addr} {Z : Nat} (hs : WS C s base Z) (m : Mem) (o : Nat) :
    m.readW (s.gpr .rdi + BitVec.ofInt 64 ((o : Int) - (C.fb : Int))) 64 = wd m base o := by
  rw [hs.rdi, wsa]

/-- Word `d` of the working space is apart from the working area at `sp`. -/
def Dj (sp base : Addr) (d : Nat) : Prop := Region.Disjoint ⟨base + BitVec.ofNat 64 d, 8⟩ ⟨sp, FRAME⟩

/-- A store to the working area keeps the working space's words apart from it. -/
theorem wd_writeW {base sp : Addr} (m : Mem) {w : Nat} (v : BitVec w) {d o : Nat} (hd : Dj sp base d)
    (ho : o + w / 8 ≤ FRAME) : wd (m.writeW (sp + BitVec.ofNat 64 o) v) base d = wd m base d := by
  unfold wd VG.Proof.Mont.word VG.Proof.Mont.off
  refine Mem.readW_writeW_sep (Region.Disjoint.sep hd ?_ ?_) (by decide)
  · simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero]; omega
  · exact Offset.contains_base sp ho (by simp only [FRAME_eq] at ho; omega)

theorem dj_of {C : Cfg} {s : State} {base : Addr} {Z : Nat} (hs : WS C s base Z) {d : Nat} (hd : d + 8 ≤ Z)
    (h : d + 8 ≤ C.fb ∨ C.fb + FRAME ≤ d) : Dj (s.gpr .rdi) base d := by
  have hn := hs.nowrap
  have hf := hs.fbZ
  simp only [FRAME_eq] at h hf
  rw [hs.rdi]
  have e1 : (base + BitVec.ofNat 64 d).toNat = base.toNat + d := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := d) (by omega), Nat.mod_eq_of_lt (by omega)]
  have e2 : (base + BitVec.ofNat 64 C.fb).toNat = base.toNat + C.fb := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := C.fb) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rcases h with h | h
  · exact Offset.disjoint_of_le (by simp only [e1, e2]; omega) (by simp only [e2, FRAME_eq]; omega)
  · exact (Offset.disjoint_of_le (by simp only [e1, e2, FRAME_eq]; omega) (by simp only [e1]; omega)).symm

/-- What the start's chunks keep beside the general-purpose registers and memory. -/
def restM (s : State) :=
  (s.xmm, s.ymmHi, s.zmmHi, s.ymmH, s.zmmHiH, s.mxcsr, s.kreg, s.rd, s.wr, s.unknowns, s.syms)

theorem restM_setMem (t : State) (m : Mem) : restM (setMem t m) = restM t := rfl
theorem restM_setReg (s : State) (r : Reg) (v : BitVec 64) : restM (s.setReg r v) = restM s := rfl
theorem restM_setFlags (s : State) (a b c d : Option Bool) : restM (s.setFlags a b c d) = restM s := rfl
theorem restM_arithFlags (s : State) {w : Nat} (x : BitVec w) (c o : Bool) : restM (arithFlags s x c o) = restM s :=
  rfl
theorem restM_wr {s s' : State} (h : restM s' = restM s) : s'.wr = s.wr := congrArg (fun x => x.2.2.2.2.2.2.2.2.1) h

/-! ## A limb -/

/-- Limb `j` of the `n` words at `b` into slot `d`. -/
theorem wlimb_ok (C : Cfg) {s : State} {base : Addr} {Z : Nat} (hs : WS C s base Z)
    (h15 : s.gpr .r15 = MASK52) {b d j n : Nat} (hj : 52 * j < 64 * n) (hb : b + 8 * n ≤ Z) (hd : d + 8 ≤ FRAME) :
    WP isa (.block (limb (fun i => wsm C (b + 8 * i)) n false (fr d) j)) s fun s' =>
      s'.mem = s.mem.writeW (s.gpr .rdi + BitVec.ofNat 64 d) (limbV n (fun i => wd s.mem base (b + 8 * i)) j) ∧
        GKeep [.rax, .rdx] s s' ∧ restM s' = restM s := by
  have hw := fr_wr hs.frame (o := d) (k := 8) hd
  have lw : ∀ i, i < n → InRegions (s.rd ++ s.wr)
      (s.gpr .rdi + BitVec.ofInt 64 (((b + 8 * i : Nat) : Int) - (C.fb : Int))) 8 :=
    fun i hi => ws_rw hs (by omega)
  have v := wsv hs s.mem
  have hi : 52 * j / 64 < n := by omega
  have l0 := lw _ hi
  unfold limb
  by_cases h1 : 52 * j % 64 ≠ 0 ∧ 52 * j / 64 + 1 < n
  · have hc : 1 ≤ 64 - 52 * j % 64 ∧ 64 - 52 * j % 64 ≤ 63 := by omega
    have l1 := lw _ h1.2
    have e := limbV_shld (n := n) (fun i => wd s.mem base (b + 8 * i)) h1.1 h1.2
    beta_reduce at e
    set_option linter.unusedSimpArgs false in
    simp only [ne_eq, h1.1, h1.2, not_false_eq_true, and_self, ↓reduceIte, Bool.false_eq_true,
      List.cons_append, List.nil_append, List.singleton_append]
    irun [State.load64, ea_wsm, l0, l1, store64_setMem, ea_fr, hw, execShld, h15, hc]
    refine ⟨?_, fun r hr => ?_, ?_⟩
    · simp only [mem_setMem, v, MASK52, e]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      set_option linter.unusedSimpArgs false in
      simp only [gpr_setMem, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags, hr.1, hr.2, ↓reduceIte]
    · set_option linter.unusedSimpArgs false in
      simp only [restM_setMem, restM_setReg, restM_arithFlags, restM_setFlags]
  · by_cases h2 : 52 * j % 64 ≠ 0
    · have h3 : 52 * j / 64 + 1 = n := by omega
      have hc : 1 ≤ 52 * j % 64 ∧ 52 * j % 64 ≤ 63 := by omega
      have e := limbV_shr (n := n) (fun i => wd s.mem base (b + 8 * i)) h2 h3
      beta_reduce at e
      have h4 : ¬ (52 * j / 64 + 1 < n) := by omega
      set_option linter.unusedSimpArgs false in
      simp only [ne_eq, h2, h4, not_false_eq_true, and_false, and_true, ↓reduceIte, Bool.false_eq_true,
        List.cons_append, List.nil_append, List.singleton_append]
      irun [State.load64, ea_wsm, l0, store64_setMem, ea_fr, hw, h15, hc]
      refine ⟨?_, fun r hr => ?_, ?_⟩
      · simp only [mem_setMem, v, MASK52, e]
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        set_option linter.unusedSimpArgs false in
        simp only [gpr_setMem, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags, hr.1, ↓reduceIte]
      · set_option linter.unusedSimpArgs false in
        simp only [restM_setMem, restM_setReg, restM_arithFlags, restM_setFlags]
    · have h2' : 52 * j % 64 = 0 := by omega
      have e := limbV_word (n := n) (fun i => wd s.mem base (b + 8 * i)) h2' hi
      beta_reduce at e
      set_option linter.unusedSimpArgs false in
      simp only [ne_eq, h2', not_true_eq_false, false_and, ↓reduceIte, Bool.false_eq_true,
        List.cons_append, List.nil_append, List.singleton_append]
      irun [State.load64, ea_wsm, l0, store64_setMem, ea_fr, hw, h15]
      refine ⟨?_, fun r hr => ?_, ?_⟩
      · simp only [mem_setMem, v, MASK52, e]
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        set_option linter.unusedSimpArgs false in
        simp only [gpr_setMem, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags, hr.1, ↓reduceIte]
      · set_option linter.unusedSimpArgs false in
        simp only [restM_setMem, restM_setReg, restM_arithFlags, restM_setFlags]

/-! ## What the start keeps -/

/-- `t` keeps `s0`'s `rdi`, `rsp`, regions and working space. -/
structure SK (base : Addr) (Z : Nat) (s0 t : State) : Prop where
  rdi : t.gpr .rdi = s0.gpr .rdi
  rsp : t.gpr .rsp = s0.gpr .rsp
  rd : t.rd = s0.rd
  wr : t.wr = s0.wr
  fr : Frame [area s0] s0.mem t.mem

/-- A word of the working space apart from the working area. -/
theorem wd_frameA {s : State} {m m' : Mem} (h : Frame [area s] m m') {base : Addr} {d : Nat}
    (hd : Dj (s.gpr .rdi) base d) : wd m' base d = wd m base d := by
  unfold wd VG.Proof.Mont.word VG.Proof.Mont.off
  refine h.readW (r := ⟨base + BitVec.ofNat 64 d, 8⟩) (Region.contains_self _ _) ?_ (by decide)
  intro r hr
  rw [List.mem_singleton.mp hr]
  exact hd

theorem SK.ws {base : Addr} {Z : Nat} {s0 t : State} (h : SK base Z s0 t) :
    ∀ d, d + 8 ≤ Z → Dj (s0.gpr .rdi) base d → wd t.mem base d = wd s0.mem base d :=
  fun _ _ hd => wd_frameA h.fr hd

/-- A store to the working area keeps the bytes apart from it. -/
theorem fr_byte {sp x : Addr} (hx : ∀ r ∈ [(⟨sp, FRAME⟩ : Region)], ¬ r.Contains x 1) {w o : Nat} (v : BitVec w)
    (ho : o + w / 8 ≤ FRAME) (m : Mem) : (m.writeW (sp + BitVec.ofNat 64 o) v) x = m x :=
  Mem.write_apply fun h' => hx _ (List.mem_singleton_self _)
    ((Offset.contains_base sp ho (by simp only [FRAME_eq] at ho; omega)).byte h')

/-- A frame with the working area's pointer rewritten. -/
theorem frame_area {s t : State} {m m' : Mem} (e : t.gpr .rdi = s.gpr .rdi) (h : Frame [area t] m m') :
    Frame [area s] m m' := by
  unfold area at h ⊢; rw [e] at h; exact h

theorem SK.refl (base : Addr) (Z : Nat) (s : State) : SK base Z s s := ⟨rfl, rfl, rfl, rfl, Frame.refl _ _⟩

theorem SK.trans {base : Addr} {Z : Nat} {s t u : State} (h : SK base Z s t) (h' : SK base Z t u) : SK base Z s u :=
  ⟨h'.rdi.trans h.rdi, h'.rsp.trans h.rsp, h'.rd.trans h.rd, h'.wr.trans h.wr,
    h.fr.trans (frame_area h.rdi h'.fr)⟩

theorem SK.scr {C : Cfg} {base : Addr} {Z : Nat} {s t : State} (h : SK base Z s t) (hs : WS C s base Z) :
    WS C t base Z := ⟨h.rdi.trans hs.rdi, h.wr ▸ hs.wr, hs.nowrap, hs.fbZ⟩

theorem SK.frame {base : Addr} {Z : Nat} {s t : State} (h : SK base Z s t) (hF : FrameOk s) : FrameOk t := by
  unfold FrameOk; rw [h.wr, h.rdi]; exact hF

/-- The `n` words at `b` are apart from the working area at `sp`. -/
def DjN (n : Nat) (sp base : Addr) (b : Nat) : Prop := ∀ i, i < n → Dj sp base (b + 8 * i)

/-- The slots outside `[lo, hi)` keep their values. -/
def SKeep (lo hi : Nat) (s0 t : State) : Prop :=
  ∀ o, o % 8 = 0 → o + 8 ≤ FRAME → (o + 8 ≤ lo ∨ hi ≤ o) →
    sl t.mem (s0.gpr .rdi) o 64 = sl s0.mem (s0.gpr .rdi) o 64

/-! ## The modulus's limbs -/

/-- The words of the modulus. -/
def Wm (C : Cfg) (m : Mem) (base : Addr) : Nat → BitVec 64 := fun i => wd m base (C.mo + 8 * i)

/-- The first `n` limbs of the modulus laid out, four times each. -/
def MvInv (C : Cfg) (base : Addr) (Z : Nat) (s0 : State) (n : Nat) (t : State) : Prop :=
  SK base Z s0 t ∧ restM t = restM s0 ∧ GKeep [.rax, .rdx] s0 t ∧
    (∀ j k, j < n → k < 4 → sl t.mem (s0.gpr .rdi) (MV + 32 * j + 8 * k) 64 = limbV C.n (Wm C s0.mem base) j) ∧
    SKeep MV (MV + 32 * n) s0 t

theorem mv_step (C : Cfg) {base : Addr} {Z : Nat} {s0 : State} (hs : WS C s0 base Z)
    (h15 : s0.gpr .r15 = MASK52) (hL : C.L ≤ 11) (hW : 52 * (C.L - 1) < 64 * C.n) (hmo : C.mo + 8 * C.n ≤ Z)
    (hD : DjN C.n (s0.gpr .rdi) base C.mo)
    {n : Nat} (hn : n < C.L) {t : State} (h : MvInv C base Z s0 n t) :
    WP isa (.block (limb (fun i => wsm C (C.mo + 8 * i)) C.n false (fr (MV + 32 * n)) n ++
      ([.mov .rax (.mem (fr (MV + 32 * n))), .store (fr (MV + 32 * n + 8)) .rax,
        .store (fr (MV + 32 * n + 16)) .rax, .store (fr (MV + 32 * n + 24)) .rax] : List Instr))) t
      (MvInv C base Z s0 (n + 1)) := by
  obtain ⟨hk, hr, hg, hv, hl⟩ := h
  have ht := hk.scr hs
  have hFt := hk.frame hs.frame
  have h15t : t.gpr .r15 = MASK52 := (hg .r15 (by decide)).trans h15
  rw [WP.block_append_iff]
  refine (wlimb_ok C ht h15t (by omega) hmo (by simp only [MV, FRAME_eq]; omega)).mono fun t1 ⟨m1, g1, r1⟩ => ?_
  have sp1 : t1.gpr .rdi = s0.gpr .rdi := (g1 .rdi (by decide)).trans hk.rdi
  have w1 : t1.wr = t.wr := restM_wr r1
  have hF1 : FrameOk t1 := by unfold FrameOk; rw [w1, sp1, ← hk.rdi]; exact hFt
  have q0 := fr_rw hF1 (o := MV + 32 * n) (k := 8) (by simp only [MV, FRAME_eq]; omega)
  have q1 := fr_wr hF1 (o := MV + 32 * n + 8) (k := 8) (by simp only [MV, FRAME_eq]; omega)
  have q2 := fr_wr hF1 (o := MV + 32 * n + 16) (k := 8) (by simp only [MV, FRAME_eq]; omega)
  have q3 := fr_wr hF1 (o := MV + 32 * n + 24) (k := 8) (by simp only [MV, FRAME_eq]; omega)
  irun [State.load64, ea_fr, q0, q1, q2, q3, store64_setMem, gpr_setMem, wr_setMem, RegUpd.wr_setReg,
    RegUpd.gpr_setReg]
  simp only [mem_setMem, sp1, m1, hk.rdi, Mem.readW_writeW_self64]
  rw [limbV_congr (w' := Wm C s0.mem base) fun i hi => hk.ws _ (by omega) (hD i hi)]
  generalize hLv : limbV C.n (Wm C s0.mem base) n = Lv
  have nb : MV + 32 * n + 32 ≤ 672 := by simp only [MV]; omega
  refine ⟨⟨?_, ?_, ?_, ?_, fun d hd => ?_⟩, ?_, fun r hr => ?_, fun j k hj hk4 => ?_, fun o h8 ho hlo => ?_⟩
  · simp only [gpr_setMem, RegUpd.gpr_setReg, show Reg.rdi ≠ Reg.rax by decide, ↓reduceIte, sp1]
  · simp only [gpr_setMem, RegUpd.gpr_setReg, show Reg.rsp ≠ Reg.rax by decide, ↓reduceIte]
    rw [g1 .rsp (by decide), hk.rsp]
  · simp only [rd_setMem, RegUpd.rd_setReg]
    rw [show t1.rd = t.rd from congrArg (fun x => x.2.2.2.2.2.2.2.1) r1, hk.rd]
  · simp only [wr_setMem, RegUpd.wr_setReg, w1, hk.wr]
  · simp only [mem_setMem]
    rw [fr_byte hd _ (by simp only [MV, FRAME_eq]; omega),
      fr_byte hd _ (by simp only [MV, FRAME_eq]; omega),
      fr_byte hd _ (by simp only [MV, FRAME_eq]; omega),
      fr_byte hd _ (by simp only [MV, FRAME_eq]; omega)]
    exact hk.fr d hd
  · simp only [restM_setMem, restM_setReg, r1, hr]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [gpr_setMem, RegUpd.gpr_setReg, hr.1, ↓reduceIte]
    rw [g1 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact hr), hg r
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact hr)]
  · simp only [mem_setMem]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [sl_wd _ _ _ _ _ (by omega) (by omega) (by omega), sl_wd _ _ _ _ _ (by omega) (by omega) (by omega),
        sl_wd _ _ _ _ _ (by omega) (by omega) (by omega), sl_wd _ _ _ _ _ (by omega) (by omega) (by omega)]
      exact hv j k hj hk4
    · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
      · rw [sl_wd _ _ _ _ _ (by omega) (by omega) (by omega), sl_wd _ _ _ _ _ (by omega) (by omega) (by omega),
          sl_wd _ _ _ _ _ (by omega) (by omega) (by omega), Nat.mul_zero, Nat.add_zero, sl_write_self, hLv]
      · rw [sl_wd _ _ _ _ _ (by omega) (by omega) (by omega), sl_wd _ _ _ _ _ (by omega) (by omega) (by omega),
          Nat.mul_one, sl_write_self, hLv]
      · rw [sl_wd _ _ _ _ _ (by omega) (by omega) (by omega), show 8 * 2 = 16 from rfl, sl_write_self, hLv]
      · rw [show 8 * 3 = 24 from rfl, sl_write_self, hLv]
  · simp only [mem_setMem]
    simp only [MV, FRAME_eq] at ho hlo ⊢
    rw [sl_wd _ _ _ _ _ (by omega) (by omega) (by omega), sl_wd _ _ _ _ _ (by omega) (by omega) (by omega),
      sl_wd _ _ _ _ _ (by omega) (by omega) (by omega), sl_wd _ _ _ _ _ (by omega) (by omega) (by omega)]
    exact hl o h8 (by simp only [FRAME_eq]; omega) (by simp only [MV]; omega)

/-- The modulus's limbs, from `s0`. -/
theorem mv_ok (C : Cfg) {base : Addr} {Z : Nat} {s0 : State} (hs : WS C s0 base Z)
    (h15 : s0.gpr .r15 = MASK52) (hL : C.L ≤ 11) (hW : 52 * (C.L - 1) < 64 * C.n) (hmo : C.mo + 8 * C.n ≤ Z)
    (hD : DjN C.n (s0.gpr .rdi) base C.mo) :
    WP isa (.block ((List.range C.L).flatMap fun j =>
      limb (fun i => wsm C (C.mo + 8 * i)) C.n false (fr (MV + 32 * j)) j ++
      ([.mov .rax (.mem (fr (MV + 32 * j))), .store (fr (MV + 32 * j + 8)) .rax,
        .store (fr (MV + 32 * j + 16)) .rax, .store (fr (MV + 32 * j + 24)) .rax] : List Instr))) s0
      (MvInv C base Z s0 C.L) := by
  refine wp_range_flatMap (M := isa) (MvInv C base Z s0) (fun n t hn h => mv_step C hs h15 hL hW hmo hD hn h) C.L
    (Nat.le_refl _) s0 ?_
  exact ⟨SK.refl _ _ _, rfl, fun _ _ => rfl, fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩

/-! ## The lanes -/

/-- The words at `b`. -/
def Wb (m : Mem) (base : Addr) (b : Nat) : Nat → BitVec 64 := fun i => wd m base (b + 8 * i)

/-- The first `n` limbs of the words at `b` in lane `l` of the staging area. -/
def LnInv (C : Cfg) (base : Addr) (Z : Nat) (s0 : State) (l b n : Nat) (t : State) : Prop :=
  SK base Z s0 t ∧ restM t = restM s0 ∧ GKeep [.rax, .rdx] s0 t ∧
    (∀ j, j < n → sl t.mem (s0.gpr .rdi) (STG + 32 * j + 8 * l) 64 = limbV C.n (Wb s0.mem base b) j) ∧
    ∀ o, o % 8 = 0 → o + 8 ≤ FRAME → (∀ j, j < n → o ≠ STG + 32 * j + 8 * l) →
      sl t.mem (s0.gpr .rdi) o 64 = sl s0.mem (s0.gpr .rdi) o 64

theorem ln_step (C : Cfg) {base : Addr} {Z : Nat} {s0 : State} (hs : WS C s0 base Z)
    (h15 : s0.gpr .r15 = MASK52) {l b : Nat} (hl : l < 4)
    (hL : C.L ≤ 11) (hW : 52 * (C.L - 1) < 64 * C.n)
    (hb : b + 8 * C.n ≤ Z) (hD : DjN C.n (s0.gpr .rdi) base b) {n : Nat} (hn : n < C.L) {t : State}
    (h : LnInv C base Z s0 l b n t) :
    WP isa (.block (limb (fun i => wsm C (b + 8 * i)) C.n false (fr (STG + 32 * n + 8 * l)) n)) t
      (LnInv C base Z s0 l b (n + 1)) := by
  obtain ⟨hk, hr, hg, hv, hkp⟩ := h
  have ht := hk.scr hs
  have h15t : t.gpr .r15 = MASK52 := (hg .r15 (by decide)).trans h15
  refine (wlimb_ok C ht h15t (by omega) hb (by simp only [STG_eq, FRAME_eq]; omega)).mono fun t1 ⟨m1, g1, r1⟩ => ?_
  rw [limbV_congr (w' := Wb s0.mem base b) fun i hi => hk.ws _ (by omega) (hD i hi)] at m1
  have sp1 : t1.gpr .rdi = s0.gpr .rdi := (g1 .rdi (by decide)).trans hk.rdi
  refine ⟨⟨sp1, (g1 .rsp (by decide)).trans hk.rsp,
    (congrArg (fun x => x.2.2.2.2.2.2.2.1) r1).trans hk.rd, (restM_wr r1).trans hk.wr, fun d hd => ?_⟩,
    r1.trans hr, fun r hr' => (g1 r hr').trans (hg r hr'), fun j hj => ?_, fun o h8 ho hne => ?_⟩
  · rw [m1, hk.rdi, fr_byte hd _ (by simp only [STG_eq, FRAME_eq]; omega)]
    exact hk.fr d hd
  · rw [m1, hk.rdi]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [sl_wd _ _ _ _ _ (by omega) (by simp only [STG_eq]; omega) (by simp only [STG_eq]; omega)]
      exact hv j hj
    · exact sl_write_self _ _ _ _
  · rw [m1, hk.rdi]
    have h1 := hne n (Nat.lt_succ_self _)
    rw [sl_wd _ _ _ _ _ (by simp only [STG_eq] at h1 ⊢; omega) (by simp only [FRAME_eq] at ho; omega)
      (by simp only [STG_eq]; omega)]
    exact hkp o h8 ho fun j hj => hne j (Nat.lt_succ_of_lt hj)

theorem ln_ok (C : Cfg) {base : Addr} {Z : Nat} {s0 : State} (hs : WS C s0 base Z)
    (h15 : s0.gpr .r15 = MASK52) {l b : Nat} (hl : l < 4)
    (hL : C.L ≤ 11) (hW : 52 * (C.L - 1) < 64 * C.n)
    (hb : b + 8 * C.n ≤ Z) (hD : DjN C.n (s0.gpr .rdi) base b) :
    WP isa (.block ((List.range C.L).flatMap fun j =>
      limb (fun i => wsm C (b + 8 * i)) C.n false (fr (STG + 32 * j + 8 * l)) j))
      s0 (LnInv C base Z s0 l b C.L) := by
  refine wp_range_flatMap (M := isa) (LnInv C base Z s0 l b) (fun n t hn h => ln_step C hs h15 hl hL hW hb hD hn h) C.L
    (Nat.le_refl _) s0 ?_
  exact ⟨SK.refl _ _ _, rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩

/-! ## The header -/

section
variable (s : State) (d : VReg) (v : BitVec 256)
theorem mem_setVy' : (s.setVy d v).mem = s.mem := (VKeep.setVy s d v).mem
theorem gpr_setVy' : (s.setVy d v).gpr = s.gpr := (VKeep.setVy s d v).gpr
theorem rd_setVy' : (s.setVy d v).rd = s.rd := (VKeep.setVy s d v).rd
theorem wr_setVy' : (s.setVy d v).wr = s.wr := (VKeep.setVy s d v).wr
theorem kreg_setVy' : (s.setVy d v).kreg = s.kreg := (VKeep.setVy s d v).kreg
end

open VG.Proof.Bignum.X86_64.Ifma (qv qv_setVy) in
theorem qword_movq (g : BitVec 64) : qword256 ((0 : BitVec 192) ++ g) 0 = g := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [qword256, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hj]

theorem qword_bcast (q : BitVec 64) {k : Nat} (hk : k < 4) : qword256 (q ++ q ++ q ++ q) k = q := by
  rw [VG.Proof.Poly1305.X86_64.Avx2.qword256_cat _ _ _ _ hk]
  split_ifs <;> rfl

open VG.Proof.Bignum.X86_64.Ifma (qv qv_setVy) in
/-- `rax` into the four quadwords of `d`. -/
theorem vq_ok (t : State) (d : VReg) :
    WP isa (.block [.eop (.vmovq d .rax), .eop (.vpbroadcastq d d)]) t fun t' =>
      t'.gpr = t.gpr ∧ t'.mem = t.mem ∧ t'.rd = t.rd ∧ t'.wr = t.wr ∧ t'.kreg = t.kreg ∧
        ∀ r k, k < 4 → qv t' r k = if r = d then t.gpr .rax else qv t r k := by
  irun [ex_eop]
  simp only [EOp.exec, gpr_setVy', mem_setVy', rd_setVy', wr_setVy', kreg_setVy', true_and]
  intro r k hk
  rw [qv_setVy]
  split_ifs with h
  · rw [qword_bcast _ hk]
    show qv _ d 0 = _
    rw [qv_setVy, ite_eq_left rfl, qword_movq]
  · show qv _ r k = _
    rw [qv_setVy, ite_eq_right h]

theorem k60v : (0x1000000000000000 : BitVec 64) = (1 : BitVec 64) <<< (60 : Nat) := by decide

/-- The header's stores of the registers and constants. -/
def hdrA : List Instr :=
  [.store (fr SAV) .rbx, .store (fr (SAV + 8)) .r12, .store (fr (SAV + 16)) .r13,
    .store (fr (SAV + 24)) .r15, .movImm64 .r15 0xfffffffffffff,
    .movImm64 .rax 0x8000000000000, .store (fr BIASC) .rax, .movImm64 .rax 0x1000000000000000, .store (fr K60) .rax]

theorem hdrA_ok (C : Cfg) {base : Addr} {Z : Nat} {s0 : State} (hs : WS C s0 base Z) :
    WP isa (.block hdrA) s0 fun t =>
      SK base Z s0 t ∧ restM t = restM s0 ∧ GKeep [.rax, .r15] s0 t ∧ t.gpr .r15 = MASK52 ∧
      sl t.mem (s0.gpr .rdi) K60 64 = (1 : BitVec 64) <<< (60 : Nat) ∧ sl t.mem (s0.gpr .rdi) SAV 64 = s0.gpr .rbx ∧
      sl t.mem (s0.gpr .rdi) (SAV + 8) 64 = s0.gpr .r12 ∧ sl t.mem (s0.gpr .rdi) (SAV + 16) 64 = s0.gpr .r13 ∧
      sl t.mem (s0.gpr .rdi) (SAV + 24) 64 = s0.gpr .r15 ∧ sl t.mem (s0.gpr .rdi) BIASC 64 = 0x8000000000000 ∧
      ∀ o, o % 8 = 0 → o + 8 ≤ FRAME → o ≠ K60 → o ≠ BIASC → o ≠ SAV → o ≠ SAV + 8 →
        o ≠ SAV + 16 → o ≠ SAV + 24 → sl t.mem (s0.gpr .rdi) o 64 = sl s0.mem (s0.gpr .rdi) o 64 := by
  have hF := hs.frame
  have w0 := fr_wr hF (o := K60) (k := 8) (by decide)
  have w1 := fr_wr hF (o := SAV) (k := 8) (by decide)
  have w2 := fr_wr hF (o := SAV + 8) (k := 8) (by decide)
  have w3 := fr_wr hF (o := SAV + 16) (k := 8) (by decide)
  have w4 := fr_wr hF (o := SAV + 24) (k := 8) (by decide)
  have w5 := fr_wr hF (o := BIASC) (k := 8) (by decide)
  unfold hdrA
  irun [store64_setMem, ea_fr, w0, w1, w2, w3, w4, w5, gpr_setMem, wr_setMem, rd_setMem, RegUpd.wr_setReg,
    RegUpd.gpr_setReg]
  refine ⟨⟨?_, ?_, ?_, ?_, fun d hd => ?_⟩, ?_, fun r hr => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun o h8 ho n0 n1 n2 n3 n4 n5 => ?_⟩
  all_goals try simp only [mem_setMem]
  · simp only [gpr_setMem, RegUpd.gpr_setReg, reduceCtorEq, ↓reduceIte]
  · simp only [gpr_setMem, RegUpd.gpr_setReg, reduceCtorEq, ↓reduceIte]
  · simp only [rd_setMem, RegUpd.rd_setReg]
  · simp only [wr_setMem, RegUpd.wr_setReg]
  · simp (disch := decide) only [fr_byte hd]
  · simp only [restM_setMem, restM_setReg]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [gpr_setMem, RegUpd.gpr_setReg, hr.1, hr.2, ↓reduceIte]
  · rfl
  all_goals try (set_option linter.unusedSimpArgs false in
    simp (disch := decide) only [sl_wd, sl_write_self, gpr_setMem, RegUpd.gpr_setReg, reduceCtorEq,
    ↓reduceIte, k60v]; done)
  simp only [K60, BIASC, SAV_eq, FRAME_eq] at n0 n1 n2 n3 n4 n5 ho ⊢
  simp (disch := omega) only [sl_wd]

open VG.Proof.Bignum.X86_64.Ifma (qv) in
theorem qv_setMem (s : State) (m : Mem) (d : VReg) (k : Nat) : qv (setMem s m) d k = qv s d k := rfl
open VG.Proof.Bignum.X86_64.Ifma (qv) in
theorem qv_setReg' (s : State) (r : Reg) (v : BitVec 64) (d : VReg) (k : Nat) : qv (s.setReg r v) d k = qv s d k := rfl
open VG.Proof.Bignum.X86_64.Ifma (qv) in
theorem qv_arith (s : State) {w : Nat} (x : BitVec w) (c o : Bool) (d : VReg) (k : Nat) :
    qv (arithFlags s x c o) d k = qv s d k := rfl

/-- The header's vector constants. -/
def hdrV (C : Cfg) : List Instr :=
  bcast MASKV 0xfffffffffffff ++ bcast BIASV 0x8000000000000 ++
  [.mov .rax (.mem (wsm C C.minv)), .alu .and .rax (.reg .r15), .eop (.vmovq MINVV .rax),
    .eop (.vpbroadcastq MINVV MINVV), ebin .vpxorq ZERO ZERO ZERO]

open VG.Proof.Bignum.X86_64.Ifma (qv qv_setVy) in
theorem hdrV_ok (C : Cfg) {base : Addr} {Z : Nat} {s : State} (hs : WS C s base Z)
    (h15 : s.gpr .r15 = MASK52) (hmi : C.minv + 8 ≤ Z) :
    WP isa (.block (hdrV C)) s fun t =>
      GKeep [.rax] s t ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.kreg = s.kreg ∧
      (∀ r k, k < 4 → r ≠ MASKV → r ≠ BIASV → r ≠ MINVV → r ≠ ZERO → qv t r k = qv s r k) ∧
      ∀ k, k < 4 → qv t MASKV k = MASK52 ∧ qv t BIASV k = 0x8000000000000 ∧
        qv t MINVV k = wd s.mem base C.minv &&& MASK52 ∧ qv t ZERO k = 0 := by
  have l0 := ws_rw hs (o := C.minv) hmi
  have v0 := wsv hs s.mem C.minv
  unfold hdrV bcast ebin
  simp only [List.cons_append, List.nil_append]
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono (Q := fun t => t = s.setReg .rax 0xfffffffffffff) (by irun) fun t1 e1 => ?_
  subst e1
  rw [show ∀ (a b : Instr) (l : List Instr), a :: b :: l = [a, b] ++ l from fun _ _ _ => rfl, WP.block_append_iff]
  refine WP.mono (vq_ok _ MASKV) fun t2 ⟨g2, m2, d2, w2, k2, q2⟩ => ?_
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono (Q := fun t => t = t2.setReg .rax 0x8000000000000) (by irun) fun t3 e3 => ?_
  subst e3
  rw [show ∀ (a b : Instr) (l : List Instr), a :: b :: l = [a, b] ++ l from fun _ _ _ => rfl, WP.block_append_iff]
  refine WP.mono (vq_ok _ BIASV) fun t4 ⟨g4, m4, d4, w4, k4, q4⟩ => ?_
  rw [show ∀ (a b : Instr) (l : List Instr), a :: b :: l = [a, b] ++ l from fun _ _ _ => rfl, WP.block_append_iff]
  have hdi4 : t4.gpr .rdi = s.gpr .rdi := by
    rw [g4]; simp only [RegUpd.gpr_setReg, reduceCtorEq, ↓reduceIte, g2]
  have l0' : InRegions (t4.rd ++ t4.wr) (s.gpr .rdi + BitVec.ofInt 64 ((C.minv : Int) - (C.fb : Int))) 8 := by
    rw [d4, w4, RegUpd.rd_setReg, RegUpd.wr_setReg, d2, w2, RegUpd.rd_setReg, RegUpd.wr_setReg]; exact l0
  have h154 : t4.gpr .r15 = MASK52 := by
    rw [g4]; simp only [RegUpd.gpr_setReg, reduceCtorEq, ↓reduceIte, g2, h15]
  generalize hA : s.gpr .rdi + BitVec.ofInt 64 ((C.minv : Int) - (C.fb : Int)) = A at l0' v0
  refine WP.mono (Q := fun t => t = (arithFlags (t4.setReg .rax (t4.mem.readW A 64))
      (t4.mem.readW A 64 &&& MASK52) false false).setReg
      .rax (t4.mem.readW A 64 &&& MASK52)) ?_ fun t5 e5 => ?_
  · irun [State.load64, ea_wsm, hdi4, hA, l0', h154]
  subst e5
  rw [show ∀ (a b : Instr) (l : List Instr), a :: b :: l = [a, b] ++ l from fun _ _ _ => rfl, WP.block_append_iff]
  refine WP.mono (vq_ok _ MINVV) fun t6 ⟨g6, m6, d6, w6, k6, q6⟩ => ?_
  obtain ⟨v, e7, hv⟩ := vs_xor_self t6 ZERO ZERO
  apply WP.of_runBlock
  refine ⟨(EOp.bin .vpxorq ZERO ZERO ZERO).exec t6, by simp only [runBlock_cons, runStep_some, runBlock_nil, ex_eop], ?_⟩
  rw [e7]
  have vk := VKeep.setVy t6 ZERO v
  have e4m : t4.mem = s.mem := by rw [m4, RegUpd.mem_setReg, m2, RegUpd.mem_setReg]
  refine ⟨fun r hr => ?_, ?_, ?_, ?_, ?_, fun r k hk h1 h2 h3 h4 => ?_, fun k hk => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [vk.gpr, g6]
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr, ↓reduceIte]
    rw [g4]; simp only [RegUpd.gpr_setReg, hr, ↓reduceIte]
    rw [g2]; simp only [RegUpd.gpr_setReg, hr, ↓reduceIte]
  · rw [vk.mem, m6, RegUpd.mem_setReg, RegUpd.mem_arithFlags, RegUpd.mem_setReg, e4m]
  · rw [vk.rd, d6, RegUpd.rd_setReg, RegUpd.rd_arithFlags, RegUpd.rd_setReg, d4, RegUpd.rd_setReg, d2,
      RegUpd.rd_setReg]
  · rw [vk.wr, w6, RegUpd.wr_setReg, RegUpd.wr_arithFlags, RegUpd.wr_setReg, w4, RegUpd.wr_setReg, w2,
      RegUpd.wr_setReg]
  · rw [vk.kreg, k6, kreg_setReg, kreg_arithFlags, kreg_setReg, k4, kreg_setReg, k2, kreg_setReg]
  · rw [qv_setVy, ite_eq_right h4, q6 _ _ hk, ite_eq_right h3, qv_setReg', qv_arith, qv_setReg', q4 _ _ hk,
      ite_eq_right h2, qv_setReg', q2 _ _ hk, ite_eq_right h1, qv_setReg']
  · have hq : ∀ r, r ≠ ZERO → qv (t6.setVy ZERO v) r k = qv t6 r k := fun r h => by
      rw [qv_setVy, ite_eq_right h]
    refine ⟨?_, ?_, ?_, by rw [qv_setVy, ite_eq_left rfl, hv k hk]⟩
    · rw [hq _ (by decide), q6 _ _ hk, ite_eq_right (by decide), qv_setReg', qv_arith, qv_setReg', q4 _ _ hk,
        ite_eq_right (by decide), qv_setReg', q2 _ _ hk, ite_eq_left rfl]
      simp only [RegUpd.gpr_setReg, ↓reduceIte]; rfl
    · rw [hq _ (by decide), q6 _ _ hk, ite_eq_right (by decide), qv_setReg', qv_arith, qv_setReg', q4 _ _ hk,
        ite_eq_left rfl]
      simp only [RegUpd.gpr_setReg, ↓reduceIte]
    · rw [hq _ (by decide), q6 _ _ hk, ite_eq_left rfl]
      simp only [RegUpd.gpr_setReg, ↓reduceIte, e4m, v0]

/-! ## One instruction on the frame -/

theorem stImm_ok {t : State} (hF : FrameOk t) {o : Nat} (ho : o + 8 ≤ FRAME) (v : BitVec 32) :
    WP isa (.block [.storeImm (fr o) v]) t fun t' =>
      t' = setMem t (t.mem.writeW (t.gpr .rdi + BitVec.ofNat 64 o) (v.signExtend 64)) := by
  have w := fr_wr hF ho
  irun [store64_setMem, ea_fr, w]

theorem st_ok {t : State} (hF : FrameOk t) {o : Nat} (ho : o + 8 ≤ FRAME) (r : Reg) :
    WP isa (.block [.store (fr o) r]) t fun t' =>
      t' = setMem t (t.mem.writeW (t.gpr .rdi + BitVec.ofNat 64 o) (t.gpr r)) := by
  have w := fr_wr hF ho
  irun [store64_setMem, ea_fr, w]

theorem evfr_ok {t : State} (hF : FrameOk t) (d : VReg) {o : Nat} (ho : o + 32 ≤ FRAME) :
    WP isa (.block [.evLoad d (fr o)]) t fun t' => VSet t t' d fun k => qword256 (sl t.mem (t.gpr .rdi) o 256) k := by
  obtain ⟨t', e, hv⟩ := ex_evLoad t d (fr o) (by rw [ea_fr]; exact fr_rw hF ho)
  apply WP.of_runBlock
  refine ⟨t', by rw [runBlock_cons, e, runStep_some, runBlock_nil], ?_⟩
  rw [ea_fr] at hv
  exact hv

theorem FrameOk.setMem {t : State} (h : FrameOk t) (m : Mem) : FrameOk (setMem t m) := h

theorem VSet.frame {s t : State} {d : VReg} {f : Nat → BitVec 64} (h : VSet s t d f) (hF : FrameOk s) : FrameOk t := by
  obtain ⟨v, rfl, -⟩ := h
  have vk := VKeep.setVy s d v
  unfold FrameOk; rw [vk.wr, vk.gpr]; exact hF

/-- The lanes' masks for `t`: zero for `f` and `g`, all ones for `d` and `e`. -/
def hdrD : List Instr :=
  [.storeImm (fr STG) 0, .storeImm (fr (STG + 8)) 0, .storeImm (fr (STG + 16)) (-1),
    .storeImm (fr (STG + 24)) (-1), .evLoad DEV (fr STG)]

open VG.Proof.Bignum.X86_64.Ifma (qv qv_setVy) in
theorem hdrD_ok {s : State} (hF : FrameOk s) :
    WP isa (.block hdrD) s fun t =>
      t.gpr = s.gpr ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.kreg = s.kreg ∧
      Frame [area s] s.mem t.mem ∧
      (∀ o, o % 8 = 0 → o + 8 ≤ FRAME → (o + 8 ≤ STG ∨ STG + 32 ≤ o) →
        sl t.mem (s.gpr .rdi) o 64 = sl s.mem (s.gpr .rdi) o 64) ∧
      (∀ r k, r ≠ DEV → k < 4 → qv t r k = qv s r k) ∧
      ∀ k, k < 4 → qv t DEV k = if k < 2 then 0 else BitVec.allOnes 64 := by
  unfold hdrD
  rw [← List.singleton_append, WP.block_append_iff]
  refine (stImm_ok hF (o := STG) (by decide) 0).mono fun t1 e1 => ?_
  subst e1
  rw [← List.singleton_append, WP.block_append_iff]
  refine (stImm_ok (hF.setMem _) (o := STG + 8) (by decide) 0).mono fun t2 e2 => ?_
  subst e2
  rw [← List.singleton_append, WP.block_append_iff]
  refine (stImm_ok ((hF.setMem _).setMem _) (o := STG + 16) (by decide) (-1)).mono fun t3 e3 => ?_
  subst e3
  rw [← List.singleton_append, WP.block_append_iff]
  refine (stImm_ok (((hF.setMem _).setMem _).setMem _) (o := STG + 24) (by decide) (-1)).mono fun t4 e4 => ?_
  subst e4
  refine (evfr_ok ((((hF.setMem _).setMem _).setMem _).setMem _) DEV (o := STG) (by decide)).mono
    fun t5 hv => ?_
  have vk := hv.keep
  refine ⟨by rw [vk.gpr, gpr_setMem, gpr_setMem, gpr_setMem, gpr_setMem],
    by rw [vk.rd, rd_setMem, rd_setMem, rd_setMem, rd_setMem],
    by rw [vk.wr, wr_setMem, wr_setMem, wr_setMem, wr_setMem],
    by rw [vk.kreg, kreg_setMem, kreg_setMem, kreg_setMem, kreg_setMem], fun d hd => ?_, fun o h8 ho hs => ?_, fun r k hr hk => ?_, fun k hk => ?_⟩
  · rw [vk.mem]
    simp only [mem_setMem, gpr_setMem]
    simp (disch := decide) only [fr_byte hd]
  · rw [vk.mem]
    simp only [mem_setMem, gpr_setMem]
    simp only [STG_eq, FRAME_eq] at ho hs ⊢
    simp (disch := omega) only [sl_wd]
  · rw [hv.qv_other hr hk]; simp only [qv_setMem]
  · rw [hv.qv_hit hk]
    simp only [gpr_setMem, mem_setMem]
    rw [qword256, sl_quad _ _ _ hk]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [sl_wd, sl_write_self, Nat.mul_zero, Nat.add_zero] <;> decide

/-! ## Lane `d` zero, and the lanes into registers -/

/-- The first `n` limbs of lane `d` zero. -/
def ZInv (s0 : State) (n : Nat) (t : State) : Prop :=
  t.gpr = s0.gpr ∧ restM t = restM s0 ∧ Frame [area s0] s0.mem t.mem ∧
    (∀ j, j < n → sl t.mem (s0.gpr .rdi) (STG + 32 * j + 16) 64 = 0) ∧
    ∀ o, o % 8 = 0 → o + 8 ≤ FRAME → (∀ j, j < n → o ≠ STG + 32 * j + 16) →
      sl t.mem (s0.gpr .rdi) o 64 = sl s0.mem (s0.gpr .rdi) o 64

theorem zr_ok {s0 : State} (hF : FrameOk s0) {L : Nat} (hL : L ≤ 11) :
    WP isa (.block ((List.range L).map fun j => .storeImm (fr (STG + 32 * j + 16)) 0)) s0 (ZInv s0 L) := by
  rw [List.map_eq_flatMap]
  refine wp_range_flatMap (M := isa) (ZInv s0) (fun n t hn8 h => ?_) L (Nat.le_refl _) s0
    ⟨rfl, rfl, Frame.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
  obtain ⟨hg, hr, hw, hv, hk⟩ := h
  have hFt : FrameOk t := by
    unfold FrameOk; rw [restM_wr hr, hg]; exact hF
  refine (stImm_ok hFt (o := STG + 32 * n + 16) (by simp only [STG_eq, FRAME_eq]; omega) 0).mono fun t1 e1 => ?_
  subst e1
  have sp : t.gpr .rdi = s0.gpr .rdi := by rw [hg]
  refine ⟨by rw [gpr_setMem, hg], by rw [restM_setMem, hr], fun d hd => ?_, fun j hj => ?_, fun o h8 ho hne => ?_⟩
  · rw [mem_setMem, sp, fr_byte hd _ (by simp only [STG_eq, FRAME_eq]; omega)]; exact hw d hd
  · rw [mem_setMem, sp]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [sl_wd _ _ _ _ _ (by omega) (by simp only [STG_eq]; omega) (by simp only [STG_eq]; omega)]
      exact hv j hj
    · rw [sl_write_self]; rfl
  · rw [mem_setMem, sp]
    have h1 := hne n (Nat.lt_succ_self _)
    rw [sl_wd _ _ _ _ _ (by simp only [STG_eq] at h1 ⊢; omega) (by simp only [FRAME_eq] at ho; omega)
      (by simp only [STG_eq]; omega)]
    exact hk o h8 ho fun j hj => hne j (Nat.lt_succ_of_lt hj)

open VG.Proof.Bignum.X86_64.Ifma (qv) in
/-- The first `n` lanes' limbs in registers. -/
def EInv (s0 : State) (n : Nat) (t : State) : Prop :=
  t.gpr = s0.gpr ∧ t.mem = s0.mem ∧ t.rd = s0.rd ∧ t.wr = s0.wr ∧ t.kreg = s0.kreg ∧
    (∀ j k, j < n → k < 4 → qv t (xr j) k = sl s0.mem (s0.gpr .rdi) (STG + 32 * j + 8 * k) 64) ∧
    ∀ r k, (∀ j, j < n → r ≠ xr j) → k < 4 → qv t r k = qv s0 r k

open VG.Proof.Bignum.X86_64.Ifma (qv) in
theorem ev_ok {s0 : State} (hF : FrameOk s0) {L : Nat} (hL : L ≤ 11) :
    WP isa (.block ((List.range L).map fun j => .evLoad (xr j) (fr (STG + 32 * j)))) s0 (EInv s0 L) := by
  rw [List.map_eq_flatMap]
  refine wp_range_flatMap (M := isa) (EInv s0) (fun n t hn8 h => ?_) L (Nat.le_refl _) s0
    ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
  obtain ⟨hg, hm, hd, hw, hk, hv, ho⟩ := h
  have hFt : FrameOk t := by
    unfold FrameOk; rw [hw, hg]; exact hF
  refine (evfr_ok hFt (xr n) (o := STG + 32 * n) (by simp only [STG_eq, FRAME_eq]; omega)).mono fun t1 h1 => ?_
  have vk := h1.keep
  refine ⟨vk.gpr.trans hg, vk.mem.trans hm, vk.rd.trans hd, vk.wr.trans hw, vk.kreg.trans hk,
    fun j k hj hk4 => ?_, fun r k hr hk4 => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · have hne : xr j ≠ xr n := xr_ne j (by omega) n (by omega) (by omega)
      rw [h1.qv_other hne hk4]; exact hv j k hj hk4
    · rw [h1.qv_hit hk4, hg, hm, qword256, sl_quad _ _ _ hk4]
  · rw [h1.qv_other (hr n (Nat.lt_succ_self _)) hk4]
    exact ho r k (fun j hj => hr j (Nat.lt_succ_of_lt hj)) hk4

/-! ## The first matrix and its masks -/

/-- The first matrix's stores and masks. -/
def c4 : List Instr :=
  [.movImm64 .rax (-0x10000000000000)] ++
  ([0, 8, 16, 24].flatMap fun o => [.store (fr (ND + o)) .rax, .storeImm (fr (NC + o)) 0]) ++
  [.mov32 .rax (.imm 15), .kmovwK .k1 .rax, .mov32 .rax (.imm 0), .kmovwK .k2 .rax]

open VG.Proof.Bignum.X86_64.Ifma (qv) in
theorem c4_ok {s : State} (hF : FrameOk s) :
    WP isa (.block c4) s fun t =>
      GKeep [.rax] s t ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ (∀ r k, qv t r k = qv s r k) ∧
      t.kreg .k1 = kmovw 15 ∧ t.kreg .k2 = kmovw 0 ∧
      Frame [area s] s.mem t.mem ∧
      (∀ o, o % 8 = 0 → o + 8 ≤ FRAME → (o + 8 ≤ ND ∨ NC + 32 ≤ o) →
        sl t.mem (s.gpr .rdi) o 64 = sl s.mem (s.gpr .rdi) o 64) ∧
      sl t.mem (s.gpr .rdi) ND 64 = -0x10000000000000 ∧ sl t.mem (s.gpr .rdi) (ND + 8) 64 = -0x10000000000000 ∧
      sl t.mem (s.gpr .rdi) (ND + 16) 64 = -0x10000000000000 ∧
      sl t.mem (s.gpr .rdi) (ND + 24) 64 = -0x10000000000000 ∧
      sl t.mem (s.gpr .rdi) NC 64 = 0 ∧ sl t.mem (s.gpr .rdi) (NC + 8) 64 = 0 ∧
      sl t.mem (s.gpr .rdi) (NC + 16) 64 = 0 ∧ sl t.mem (s.gpr .rdi) (NC + 24) 64 = 0 := by
  have w0 := fr_wr hF (o := ND) (k := 8) (by decide)
  have w1 := fr_wr hF (o := ND + 8) (k := 8) (by decide)
  have w2 := fr_wr hF (o := ND + 16) (k := 8) (by decide)
  have w3 := fr_wr hF (o := ND + 24) (k := 8) (by decide)
  have w4 := fr_wr hF (o := NC) (k := 8) (by decide)
  have w5 := fr_wr hF (o := NC + 8) (k := 8) (by decide)
  have w6 := fr_wr hF (o := NC + 16) (k := 8) (by decide)
  have w7 := fr_wr hF (o := NC + 24) (k := 8) (by decide)
  unfold c4
  irun [List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, store64_setMem,
    ea_fr, w0, w1, w2, w3, w4, w5, w6, w7, gpr_setMem, wr_setMem, rd_setMem, RegUpd.wr_setReg, RegUpd.gpr_setReg,
    execAlu32, readSrc32, State.setReg32, State.setK_gpr, State.setK_wr, State.setK_rd, Nat.add_zero]
  set_option linter.unusedSimpArgs false in
  simp only [RegUpd.mem_setReg, RegUpd.rd_setReg, RegUpd.wr_setReg, mem_setMem, rd_setMem, wr_setMem,
    State.setK_mem, State.setK_rd, State.setK_wr, kreg_setK, kreg_setReg, kreg_setMem, ↓reduceIte, reduceCtorEq]
  refine ⟨fun r hr => ?_, fun r k => rfl, rfl, trivial, fun d hd => ?_, fun o h8 ho hs => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [State.setK_gpr, gpr_setMem, RegUpd.gpr_setReg, hr, ↓reduceIte]
  · simp (disch := decide) only [fr_byte hd]
  · simp only [ND, NC, FRAME_eq] at ho hs ⊢
    simp (disch := omega) only [sl_wd]
  · set_option linter.unusedSimpArgs false in
    simp (disch := decide) only [sl_wd, sl_write_self, true_and, and_true]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## The first low words -/

/-- The first pass's words from the low words of `-m` and `-x`. -/
def lw (C : Cfg) : List Instr :=
  [.mov .r9 (.mem (wsm C C.mo)), .neg .r9, .mov .r12 (.reg .r9), .alu32 .and .r12 (.imm 0x3ffffff),
    .mov .rax (.reg .r9), .shift .shr .rax 26, .store (fr FH) .rax, .shift .shl .r9 38, .shift .shr .r9 32,
    .mov .rbx (.mem (wsm C C.x)), .neg .rbx, .mov32 .rax (.reg .rbx), .alu32 .and .rax (.imm 0x3ffffff),
    .store (fr G0) .rax, .mov .rax (.reg .rbx), .shift .shr .rax 26, .store (fr GH) .rax,
    .shift .shl .rbx 38, .shift .shr .rbx 31, .alu .or .rbx (.mem (fr K60)),
    .alu32 .xor .r11 (.reg .r11), .alu32 .xor .r10 (.reg .r10)]

/-- The registers `lw` writes. -/
def LwRegs : List Reg := [.rax, .rbx, .r9, .r10, .r11, .r12]

open VG.Proof.Bignum.X86_64.Ifma (qv) in
theorem lw_ok (C : Cfg) {base : Addr} {Z : Nat} {s : State} (hs : WS C s base Z)
    (hmo : C.mo + 8 ≤ Z) (hx : C.x + 8 ≤ Z) (hDx : Dj (s.gpr .rdi) base C.x) :
    WP isa (.block (lw C)) s fun t =>
      let fl := 0 - wd s.mem base C.mo
      let gl := 0 - wd s.mem base C.x
      GKeep LwRegs s t ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.kreg = s.kreg ∧ (∀ r k, qv t r k = qv s r k) ∧
      t.gpr .r9 = (fl <<< 38) >>> 32 ∧ t.gpr .r12 = fl &&& 0x3ffffff ∧
      t.gpr .rbx = ((gl <<< 38) >>> 31) ||| sl s.mem (s.gpr .rdi) K60 64 ∧ t.gpr .r11 = 0 ∧
      t.gpr .r10 = 0 ∧
      sl t.mem (s.gpr .rdi) FH 64 = fl >>> 26 ∧ sl t.mem (s.gpr .rdi) G0 64 = gl &&& 0x3ffffff ∧
      sl t.mem (s.gpr .rdi) GH 64 = gl >>> 26 ∧
      Frame [area s] s.mem t.mem ∧
      (∀ o, o % 8 = 0 → o + 8 ≤ FRAME → o ≠ FH → o ≠ G0 → o ≠ GH →
        sl t.mem (s.gpr .rdi) o 64 = sl s.mem (s.gpr .rdi) o 64) := by
  have hF := hs.frame
  have l0 := ws_rw hs hmo
  have l1 := ws_rw hs hx
  have v := wsv hs
  have w0 := fr_wr hF (o := FH) (k := 8) (by decide)
  have w1 := fr_wr hF (o := G0) (k := 8) (by decide)
  have w2 := fr_wr hF (o := GH) (k := 8) (by decide)
  have r6 := fr_rw hF (o := K60) (k := 8) (by decide)
  have ex : ∀ v : BitVec 64, wd (s.mem.writeW (s.gpr .rdi + BitVec.ofNat 64 FH) v) base C.x =
      wd s.mem base C.x := fun v => wd_writeW s.mem v hDx (by decide)
  unfold lw
  irun [State.load64, ea_wsm, l0, l1, v, store64_setMem, ea_fr, w0, w1, w2, gpr_setMem, wr_setMem, rd_setMem,
    mem_setMem, ex, execNeg, execAlu32, readSrc32, State.setReg32, and32_zext', r6]
  bd_fin [LwRegs, mask26, zx32, c26, readW_sl]
  refine ⟨fun r k => rfl, fun d hd => ?_, fun o h8 ho n1 n2 n3 => ?_⟩
  · rw [fr_byte hd _ (by decide), fr_byte hd _ (by decide), fr_byte hd _ (by decide)]
  · simp only [FH, G0, GH, FRAME_eq] at n1 n2 n3 ho ⊢
    simp (disch := omega) only [sl_wd]

/-! ## What keeps the vector and mask registers -/

open VG.Proof.Bignum.X86_64.Ifma (qv) in
theorem qv_restM {s t : State} (h : restM t = restM s) (r : VReg) (k : Nat) : qv t r k = qv s r k := by
  have h1 : t.xmm = s.xmm := congrArg (·.1) h
  have h2 : t.ymmHi = s.ymmHi := congrArg (·.2.1) h
  have h3 : t.ymmH = s.ymmH := congrArg (·.2.2.2.1) h
  cases r <;> simp only [qv, State.vy, State.ymm, h1, h2, h3]

theorem kreg_restM {s t : State} (h : restM t = restM s) : t.kreg = s.kreg := congrArg (·.2.2.2.2.2.2.1) h

/-! ## The start in pieces -/

/-- `rdi` to the working area. -/
def adi (C : Cfg) : List Instr := [.alu .add .rdi (.imm (BitVec.ofNat 32 C.fb))]

theorem sx_fb {f : Nat} (h : f < 2 ^ 31) : (BitVec.ofNat 32 f).signExtend 64 = BitVec.ofNat 64 f := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (BitVec.msb_eq_false_iff_two_mul_lt.mpr
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)),
    BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)]

theorem adi_ok (C : Cfg) {base : Addr} {Z : Nat} {s : State} (hdi : s.gpr .rdi = base)
    (hw : VG.Proof.Mont.X86_64.Begins s.wr base Z) (hn : base.toNat + Z ≤ 2 ^ 64) (hZ : C.fb + FRAME ≤ Z)
    (hfb : C.fb < 2 ^ 31) :
    WP isa (.block (adi C)) s fun t =>
      WS C t base Z ∧ GKeep [.rdi] s t ∧ restM t = restM s ∧ t.mem = s.mem := by
  unfold adi
  irun
  refine ⟨⟨?_, ?_, hn, hZ⟩, fun r hr => ?_, ?_⟩
  · simp only [RegUpd.gpr_setReg, ↓reduceIte, hdi, sx_fb hfb]
  · simp only [RegUpd.wr_setReg, RegUpd.wr_arithFlags]; exact hw
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr, ↓reduceIte]
  · simp only [restM_setReg, restM_arithFlags]

def mvc (C : Cfg) : List Instr :=
  (List.range C.L).flatMap fun j =>
    limb (fun i => wsm C (C.mo + 8 * i)) C.n false (fr (MV + 32 * j)) j ++
    [.mov .rax (.mem (fr (MV + 32 * j))), .store (fr (MV + 32 * j + 8)) .rax,
      .store (fr (MV + 32 * j + 16)) .rax, .store (fr (MV + 32 * j + 24)) .rax]
def lnc (C : Cfg) (l b : Nat) : List Instr :=
  (List.range C.L).flatMap fun j => limb (fun i => wsm C (b + 8 * i)) C.n false (fr (STG + 32 * j + 8 * l)) j
def zrc (C : Cfg) : List Instr := (List.range C.L).map fun j => .storeImm (fr (STG + 32 * j + 16)) 0
def evc (C : Cfg) : List Instr := (List.range C.L).map fun j => .evLoad (xr j) (fr (STG + 32 * j))

theorem start_eq (C : Cfg) : start C = adi C ++ hdrA ++ (hdrV C ++ (hdrD ++ (mvc C ++ (lnc C 0 C.mo ++ (lnc C 1 C.x ++
    (lnc C 3 C.st ++ (zrc C ++ (evc C ++ ([ebin .vpaddq (xr (C.L - 1)) (xr (C.L - 1)) BIASV] ++ (c4 ++ lw C)))))))))) := by
  simp only [start, adi, hdrA, hdrV, hdrD, mvc, lnc, zrc, evc, c4, lw, List.append_assoc, List.cons_append,
    List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

end VG.Proof.Weierstrass.X86_64.Inv52
