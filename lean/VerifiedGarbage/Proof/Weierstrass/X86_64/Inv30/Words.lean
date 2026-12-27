module

public import VerifiedGarbage.Impl.Weierstrass.X86_64.Inv52
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Side1
public import VerifiedGarbage.Proof.Mont.X86_64.Words
public import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Weierstrass.X86_64.InvPacked
import VerifiedGarbage.Proof.X448.X86_64.Chain
import VerifiedGarbage.Proof.Divstep52.Basic
import Mathlib.Data.Int.ModEq

/-!
# The P-384 AVX2 inversion on x86-64: the end, from `d`'s words

What the AVX2 inversion (`Impl.Weierstrass.X86_64.Inv30`) runs once `d` is seven words in
`r8`–`r14`, as the IFMA inversion's six-word end (`Impl.Weierstrass.X86_64.Inv52.finish6`) does
(the top signed): the working space read through `rdi` at the working area
(`WSB`), `d` negated if `f = -1` (`ngcAt_ok`), `32 m` added (`a32_ok`), one
reduction by `2^19` (`rdc_ok`), the conditional subtraction and the result's
stores (`csc_ok`), and their integer facts (`div19`, `fin_int`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.Inv30

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64.Inv52
open VG.Proof.Weierstrass.X86_64.Inv52

/-- `rdi` at the working area `fb` of the working space at `base` (`Z` bytes, writable). -/
structure WSB (C : Cfg) (s : State) (base : Addr) (Z : Nat) : Prop where
  rdi : s.gpr .rdi = base + BitVec.ofNat 64 C.fb
  wr : (⟨base, Z⟩ : Region) ∈ s.wr
  nowrap : base.toNat + Z ≤ 2 ^ 64

/-- Six words as a number. -/
def val6 (w : Nat → Nat) : Nat :=
  w 0 + 2 ^ 64 * (w 1 + 2 ^ 64 * (w 2 + 2 ^ 64 * (w 3 + 2 ^ 64 * (w 4 + 2 ^ 64 * w 5))))


/-- A word of the working space. -/
abbrev wsw (m : Mem) (base : Addr) (d : Nat) : BitVec 64 := VG.Proof.Mont.word m base d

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


theorem ws_rw {C : Cfg} {s : State} {base : Addr} {Z : Nat} (hs : WSB C s base Z) {o : Nat}
    (ho : o + 8 ≤ Z) : InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofInt 64 ((o : Int) - (C.fb : Int))) 8 := by
  rw [hs.rdi, wsa]
  exact ⟨_, List.mem_append_right _ hs.wr, Offset.contains_base base ho (by have := hs.nowrap; omega)⟩

/-- A word of the working space read through `rdi`. -/
theorem wsv {C : Cfg} {s : State} {base : Addr} {Z : Nat} (hs : WSB C s base Z) (m : Mem) (o : Nat) :
    m.readW (s.gpr .rdi + BitVec.ofInt 64 ((o : Int) - (C.fb : Int))) 64 = wsw m base o := by
  rw [hs.rdi, wsa]


/-- What the start's chunks keep beside the general-purpose registers and memory. -/
def restM (s : State) :=
  (s.xmm, s.ymmHi, s.zmmHi, s.ymmH, s.zmmHiH, s.mxcsr, s.kreg, s.rd, s.wr, s.unknowns, s.syms)

theorem restM_setMem (t : State) (m : Mem) : restM (setMem t m) = restM t := rfl
theorem restM_setReg (s : State) (r : Reg) (v : BitVec 64) : restM (s.setReg r v) = restM s := rfl
theorem restM_setFlags (s : State) (a b c d : Option Bool) : restM (s.setFlags a b c d) = restM s := rfl
theorem restM_arithFlags (s : State) {w : Nat} (x : BitVec w) (c o : Bool) : restM (arithFlags s x c o) = restM s :=
  rfl
theorem restM_wr {s s' : State} (h : restM s' = restM s) : s'.wr = s.wr := congrArg (fun x => x.2.2.2.2.2.2.2.2.1) h


theorem sx_fb {f : Nat} (h : f < 2 ^ 31) : (BitVec.ofNat 32 f).signExtend 64 = BitVec.ofNat 64 f := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (BitVec.msb_eq_false_iff_two_mul_lt.mpr
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)),
    BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)]


/-- The words at `b`. -/
def Wb (m : Mem) (base : Addr) (b : Nat) : Nat → BitVec 64 := fun i => wsw m base (b + 8 * i)


theorem or_disj (hi lo : BitVec 64) (k : Nat) (hlo : lo.toNat < 2 ^ k) (hd : 2 ^ k ∣ hi.toNat) :
    (hi ||| lo).toNat = hi.toNat + lo.toNat := by
  rw [BitVec.toNat_or]
  obtain ⟨c, hc⟩ := hd
  rw [hc, ← Nat.two_pow_add_eq_or_of_lt hlo c]

theorem or_disj' (lo hi : BitVec 64) (k : Nat) (hlo : lo.toNat < 2 ^ k) (hd : 2 ^ k ∣ hi.toNat) :
    (lo ||| hi).toNat = hi.toNat + lo.toNat := by
  rw [BitVec.or_comm]; exact or_disj hi lo k hlo hd

theorem shl_toNat (x : BitVec 64) (n : Nat) : (x <<< n).toNat = x.toNat * 2 ^ n % 2 ^ 64 := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem shr_toNat (x : BitVec 64) (n : Nat) : (x >>> n).toNat = x.toNat / 2 ^ n := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem sar_toNat (x : BitVec 64) (n : Nat) :
    ((x.sshiftRight n).toNat : Int) % 2 ^ 64 = (x.toInt / 2 ^ n) % 2 ^ 64 := by
  have h := BitVec.toInt_sshiftRight (x := x) (n := n)
  rw [Int.shiftRight_eq_div_pow, Nat.cast_pow, Nat.cast_ofNat] at h
  rw [← h, BitVec.toInt_eq_toNat_cond]
  have := (x.sshiftRight n).isLt
  split <;> push_cast <;> omega

/-- Seven words as a number. -/
def val7 (w : Nat → Nat) : Nat :=
  w 0 + 2 ^ 64 * (w 1 + 2 ^ 64 * (w 2 + 2 ^ 64 * (w 3 + 2 ^ 64 * (w 4 + 2 ^ 64 * (w 5 + 2 ^ 64 * w 6)))))


def a32 (C : Cfg) : List Instr :=
  [.mov .r15 (.mem (wsm C (C.mo + 40))), .mov .rsi (.mem (wsm C (C.mo + 32))), .shld .r15 .rsi 5,
    .mov .rdx (.mem (wsm C (C.mo + 24))), .shld .rsi .rdx 5, .mov .rcx (.mem (wsm C (C.mo + 16))), .shld .rdx .rcx 5,
    .mov .rbx (.mem (wsm C (C.mo + 8))), .shld .rcx .rbx 5, .mov .rax (.mem (wsm C C.mo)), .shld .rbx .rax 5,
    .shift .shl .rax 5,
    .alu .add .r8 (.reg .rax), .alu .adc .r9 (.reg .rbx), .alu .adc .r10 (.reg .rcx), .alu .adc .r11 (.reg .rdx),
    .alu .adc .r12 (.reg .rsi), .alu .adc .r13 (.reg .r15), .alu .adc .r14 (.imm 0),
    .mov .r15 (.mem (wsm C (C.mo + 40))), .shift .shr .r15 59, .alu .add .r14 (.reg .r15)]

def rdc (C : Cfg) : List Instr :=
  [.mov .rdx (.mem (wsm C C.minv)), .imul .rdx .r8, .alu32 .and .rdx (.imm 0x7ffff), .alu32 .xor .r15 (.reg .r15)] ++
  ((List.range 6).flatMap fun i =>
    [.mulx .rcx .rax (.mem (wsm C (C.mo + 8 * i))), .adcx (w i) (.reg .rax), .adox (w (i + 1)) (.reg .rcx)]) ++
  [.mov32 .rax (.imm 0), .adcx .r14 (.reg .rax), .adox .r15 (.reg .rax), .adcx .r15 (.reg .rax)] ++
  (List.range 7).map (fun k => .shld (w (7 - k)) (w (6 - k)) 45)

def csc (C : Cfg) : List Instr :=
  ((List.range 6).map fun i => .mov ([Reg.rax, .rbx, .rcx, .rdx, .rsi, .r8].getD i .rax) (.reg (w (i + 1)))) ++
  ((List.range 6).map fun i =>
    .alu (if i = 0 then .sub else .sbb) ([Reg.rax, .rbx, .rcx, .rdx, .rsi, .r8].getD i .rax)
      (.mem (wsm C (C.mo + 8 * i)))) ++
  [.alu .sbb .r15 (.imm 0)] ++
  ((List.range 6).flatMap fun i =>
    let r := [Reg.rax, .rbx, .rcx, .rdx, .rsi, .r8].getD i .rax
    [.cmov .b r (.reg (w (i + 1))), .store (wsm C (C.out + 8 * i)) r])


/-! ## Negated if `f = -1` -/

/-- The sign of `f` from bit 1 of its low limb at `src`, and the words complemented by it. -/
def ngA (src : MemOp) : List Instr :=
  [.mov .rcx (.mem src), .shift32 .shr .rcx 1, .alu32 .and .rcx (.imm 1), .mov .rdx (.reg .rcx), .neg .rdx,
    .alu .xor .r8 (.reg .rdx), .alu .xor .r9 (.reg .rdx), .alu .xor .r10 (.reg .rdx), .alu .xor .r11 (.reg .rdx),
    .alu .xor .r12 (.reg .rdx), .alu .xor .r13 (.reg .rdx), .alu .xor .r14 (.reg .rdx)]

def ngB : List Instr :=
  [.alu .add .r8 (.reg .rcx), .alu .adc .r9 (.imm 0), .alu .adc .r10 (.imm 0), .alu .adc .r11 (.imm 0),
    .alu .adc .r12 (.imm 0), .alu .adc .r13 (.imm 0), .alu .adc .r14 (.imm 0)]

/-- `d`'s seven words negated modulo `2^448` if `f = -1`, its low limb at `src`. -/
def ngcAt (src : MemOp) : List Instr :=
  [.mov .rcx (.mem src), .shift32 .shr .rcx 1, .alu32 .and .rcx (.imm 1), .mov .rdx (.reg .rcx), .neg .rdx] ++
  (List.range 7).map (fun i => .alu .xor (w i) (.reg .rdx)) ++
  [.alu .add .r8 (.reg .rcx)] ++ (List.range 6).map (fun i => .alu .adc (w (i + 1)) (.imm 0))

theorem ngcAt_eq (src : MemOp) : ngcAt src = ngA src ++ ngB := rfl

/-- Bit 1 of `f`'s low limb, `1` for `f = -1`. -/
def cbit (F0 : BitVec 64) : BitVec 64 :=
  BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 F0 >>> 1)) &&& 1)

theorem cbit_toNat (F0 : BitVec 64) : (cbit F0).toNat = F0.toNat / 2 % 2 := by
  simp only [cbit, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (1 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]
  omega

theorem ngA_ok {src : MemOp} {s : State} {F0 : BitVec 64} (hf : s.load64 (s.ea src) = some F0) :
    WP isa (.block (ngA src)) s fun t => t.gpr .rcx = cbit F0 ∧ (∀ i, i < 7 → t.gpr (w i) = s.gpr (w i) ^^^ (0 - cbit F0)) ∧
      GKeep [.rcx, .rdx, .r8, .r9, .r10, .r11, .r12, .r13, .r14] s t ∧ restM t = restM s ∧ t.mem = s.mem := by
  irun [ngA, hf, execShift32, execAlu32, execNeg, readSrc32]
  refine ⟨rfl, fun i hi => ?_, fun r hr => ?_, ?_⟩
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · set_option linter.unusedSimpArgs false in
      simp only [w, W8, List.getD_cons_zero, List.getD_cons_succ, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags,
        RegUpd.gpr_setFlags, reduceCtorEq, ↓reduceIte, cbit]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hr
    set_option linter.unusedSimpArgs false in
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags, State.setReg32, h0, h1, h2, h3, h4,
      h5, h6, h7, h8, ↓reduceIte]
  · set_option linter.unusedSimpArgs false in
    simp only [restM_setReg, restM_arithFlags, restM_setFlags, State.setReg32]

/-- The seven words of `r8`–`r14`. -/
def W7 (s : State) : Nat := val7 fun i => (s.gpr (w i)).toNat

private theorem rv_W7 (s : State) :
    VG.Proof.X448.X86_64.rv s [.r8, .r9, .r10, .r11, .r12, .r13, .r14] = W7 s := by
  simp only [VG.Proof.X448.X86_64.rv, W7, val7, w, W8, List.getD_cons_zero, List.getD_cons_succ, Nat.mul_zero,
    Nat.add_zero]

private theorem stable_imm0 (X : List Reg) (s : State) : VG.Proof.X448.X86_64.Stable X s (.imm 0) 0 :=
  fun _ _ _ _ _ => rfl

private theorem ngB_eq : ngB = VG.Impl.X448.X86_64.chain .add .adc [.r8, .r9, .r10, .r11, .r12, .r13, .r14]
    [.reg .rcx, .imm 0, .imm 0, .imm 0, .imm 0, .imm 0, .imm 0] := rfl

theorem ngB_ok {s : State} {c : BitVec 64} (hc : s.gpr .rcx = c) :
    WP isa (.block ngB) s fun t => (W7 t : Int) % (2 ^ 64) ^ 7 = (W7 s + c.toNat) % (2 ^ 64) ^ 7 ∧
      GKeep [.r8, .r9, .r10, .r11, .r12, .r13, .r14] s t ∧ restM t = restM s ∧ t.mem = s.mem := by
  have A : WP isa (.block ngB) s fun t => restM t = restM s := by
    irun [ngB, RegUpd.cf_setReg, RegUpd.cf_arithFlags]
    set_option linter.unusedSimpArgs false in
    simp only [restM_setReg, restM_arithFlags, restM_setFlags]
  rw [ngB_eq] at A ⊢
  refine (WP.and (VG.Proof.X448.X86_64.add_chain_ok [.r8, .r9, .r10, .r11, .r12, .r13, .r14] s .r8
    [.r9, .r10, .r11, .r12, .r13, .r14] (.reg .rcx) [.imm 0, .imm 0, .imm 0, .imm 0, .imm 0, .imm 0] c
    [0, 0, 0, 0, 0, 0] (fun _ h => h) (by decide) rfl
    (fun t hg _ _ _ => by simp only [readSrc]; rw [hg .rcx (by decide), hc])
    (.cons (stable_imm0 _ _) (.cons (stable_imm0 _ _) (.cons (stable_imm0 _ _) (.cons (stable_imm0 _ _)
      (.cons (stable_imm0 _ _) (.cons (stable_imm0 _ _) .nil))))))) A).mono fun t ⟨⟨c', _, hv, hk⟩, hr⟩ => ?_
  rw [rv_W7] at hv
  rw [rv_W7] at hv
  rw [Nat.pow_mul] at hv
  rw [show ([Reg.r8, .r9, .r10, .r11, .r12, .r13, .r14] : List Reg).length = 7 from rfl] at hv
  refine ⟨?_, hk.1, hr, hk.2.1⟩
  simp only [VG.Proof.X448.X86_64.wv, show (0 : BitVec 64).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero] at hv
  have hv' : (W7 t : Int) + (2 ^ 64) ^ 7 * c'.toNat = W7 s + c.toNat := by exact_mod_cast hv
  rw [← hv', Int.add_mul_emod_self_left]

theorem xor_toNat (x : BitVec 64) (c : BitVec 64) (hc : c.toNat < 2) :
    (x ^^^ (0 - c)).toNat = if c.toNat = 1 then 2 ^ 64 - 1 - x.toNat else x.toNat := by
  rcases (by omega : c.toNat = 0 ∨ c.toNat = 1) with h | h
  · obtain rfl : c = 0 := BitVec.eq_of_toNat_eq h
    simp
  · rw [show c = 1 from BitVec.eq_of_toNat_eq h, show (0 : BitVec 64) - 1 = BitVec.allOnes 64 from rfl,
      BitVec.xor_allOnes, BitVec.toNat_not]
    simp only [show (1 : BitVec 64).toNat = 1 from rfl, ↓reduceIte]

/-- The words negated modulo `2^448` if `f = -1` (bit 1 of `f`'s low limb, at `src`). -/
theorem ngcAt_ok {src : MemOp} {s : State} {F0 : BitVec 64} (hf : s.load64 (s.ea src) = some F0) :
    WP isa (.block (ngcAt src)) s fun t =>
      (W7 t : Int) % (2 ^ 64) ^ 7 = (if F0.toNat / 2 % 2 = 1 then -(W7 s : Int) else W7 s) % (2 ^ 64) ^ 7 ∧
      GKeep [.rcx, .rdx, .r8, .r9, .r10, .r11, .r12, .r13, .r14] s t ∧ restM t = restM s ∧ t.mem = s.mem := by
  rw [ngcAt_eq, WP.block_append_iff]
  refine (ngA_ok hf).mono fun t1 ⟨c1, x1, g1, r1, m1⟩ => ?_
  refine (ngB_ok c1).mono fun t ⟨v, g, r, m⟩ => ⟨?_, fun x hx => ?_, r.trans r1, m.trans m1⟩
  · rw [v]
    have hc := cbit_toNat F0
    have hlt : (cbit F0).toNat < 2 := by omega
    have e : ∀ i, i < 7 → (t1.gpr (w i)).toNat =
        if (cbit F0).toNat = 1 then 2 ^ 64 - 1 - (s.gpr (w i)).toNat else (s.gpr (w i)).toNat := fun i hi => by
      rw [x1 i hi, xor_toNat _ _ hlt]
    have b0 := (s.gpr (w 0)).isLt; have b1 := (s.gpr (w 1)).isLt; have b2 := (s.gpr (w 2)).isLt
    have b3 := (s.gpr (w 3)).isLt; have b4 := (s.gpr (w 4)).isLt; have b5 := (s.gpr (w 5)).isLt
    have b6 := (s.gpr (w 6)).isLt
    simp only [W7, val7]
    rw [e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide), e 5 (by decide),
      e 6 (by decide), hc]
    by_cases h : F0.toNat / 2 % 2 = 1 <;> simp only [h, ↓reduceIte] <;> push_cast <;> omega
  · rw [g x fun h => hx (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide), g1 x hx]

/-! ## `32 m` added -/


theorem WSB.of {C : Cfg} {s t : State} {base : Addr} {Z : Nat} (hs : WSB C s base Z) (hg : t.gpr .rdi = s.gpr .rdi)
    (hw : t.wr = s.wr) : WSB C t base Z := ⟨hg ▸ hs.rdi, hw ▸ hs.wr, hs.nowrap⟩


def a32A (C : Cfg) : List Instr :=
  [.mov .r15 (.mem (wsm C (C.mo + 40))), .mov .rsi (.mem (wsm C (C.mo + 32))), .shld .r15 .rsi 5,
    .mov .rdx (.mem (wsm C (C.mo + 24))), .shld .rsi .rdx 5, .mov .rcx (.mem (wsm C (C.mo + 16))), .shld .rdx .rcx 5,
    .mov .rbx (.mem (wsm C (C.mo + 8))), .shld .rcx .rbx 5, .mov .rax (.mem (wsm C C.mo)), .shld .rbx .rax 5,
    .shift .shl .rax 5]

def a32B : List Instr :=
  [.alu .add .r8 (.reg .rax), .alu .adc .r9 (.reg .rbx), .alu .adc .r10 (.reg .rcx), .alu .adc .r11 (.reg .rdx),
    .alu .adc .r12 (.reg .rsi), .alu .adc .r13 (.reg .r15), .alu .adc .r14 (.imm 0)]

def a32C (C : Cfg) : List Instr :=
  [.mov .r15 (.mem (wsm C (C.mo + 40))), .shift .shr .r15 59, .alu .add .r14 (.reg .r15)]

theorem a32_eq (C : Cfg) : a32 C = a32A C ++ (a32B ++ a32C C) := rfl

/-- `32 m`'s seven words from `m`'s six. -/
def S32w (m : Nat → BitVec 64) : Nat → BitVec 64
  | 0 => m 0 <<< 5
  | 6 => m 5 >>> 59
  | i + 1 => m (i + 1) <<< 5 ||| m i >>> 59

def A32R : List Reg := [.rax, .rbx, .rcx, .rdx, .rsi, .r15]

theorem a32A_ok (C : Cfg) {s : State} {base : Addr} {Z : Nat} (hs : WSB C s base Z) (hmo : C.mo + 48 ≤ Z) :
    WP isa (.block (a32A C)) s fun t => (∀ i, i < 6 → t.gpr (A32R.getD i .rax) = S32w (Wb s.mem base C.mo) i) ∧
      GKeep A32R s t ∧ restM t = restM s ∧ t.mem = s.mem := by
  have l0 := ws_rw hs (o := C.mo) (by omega)
  have l1 := ws_rw hs (o := C.mo + 8) (by omega)
  have l2 := ws_rw hs (o := C.mo + 16) (by omega)
  have l3 := ws_rw hs (o := C.mo + 24) (by omega)
  have l4 := ws_rw hs (o := C.mo + 32) (by omega)
  have l5 := ws_rw hs (o := C.mo + 40) (by omega)
  have v := wsv hs s.mem
  irun [a32A, State.load64, ea_wsm, l0, l1, l2, l3, l4, l5, v, execShld]
  refine ⟨fun i hi => ?_, fun r hr => ?_, ?_⟩
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    · set_option linter.unusedSimpArgs false in
      simp only [A32R, List.getD_cons_zero, List.getD_cons_succ, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags,
        RegUpd.gpr_setFlags, reduceCtorEq, ↓reduceIte, S32w, Wb, Nat.mul_zero, Nat.add_zero, Nat.reduceMul,
        Nat.reduceSub]
  · simp only [A32R, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hr
    set_option linter.unusedSimpArgs false in
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags, h0, h1, h2, h3, h4, h5,
      ↓reduceIte]
  · set_option linter.unusedSimpArgs false in
    simp only [restM_setReg, restM_arithFlags, restM_setFlags]

theorem S32_mid (a b : BitVec 64) : (a <<< 5 ||| b >>> 59).toNat = a.toNat * 2 ^ 5 % 2 ^ 64 + b.toNat / 2 ^ 59 := by
  have := b.isLt
  rw [or_disj _ _ 5 (by rw [shr_toNat]; omega) (by rw [shl_toNat]; exact ⟨a.toNat % 2 ^ 59, by omega⟩), shl_toNat,
    shr_toNat]

theorem S32_val (m : Nat → BitVec 64) :
    val7 (fun i => (S32w m i).toNat) = 32 * val6 (fun i => (m i).toNat) := by
  have e1 := S32_mid (m 1) (m 0); have e2 := S32_mid (m 2) (m 1); have e3 := S32_mid (m 3) (m 2)
  have e4 := S32_mid (m 4) (m 3); have e5 := S32_mid (m 5) (m 4)
  have b0 := (m 0).isLt; have b1 := (m 1).isLt; have b2 := (m 2).isLt; have b3 := (m 3).isLt
  have b4 := (m 4).isLt; have b5 := (m 5).isLt
  simp only [val7, val6, S32w]
  rw [e1, e2, e3, e4, e5, shl_toNat, shr_toNat]
  omega

/-- The first six words of `32 m`, as a number. -/
def S6v (s : State) : Nat := val7 fun i => if i < 6 then (s.gpr (A32R.getD i .rax)).toNat else 0

private theorem a32B_eq : a32B = VG.Impl.X448.X86_64.chain .add .adc [.r8, .r9, .r10, .r11, .r12, .r13, .r14]
    [.reg .rax, .reg .rbx, .reg .rcx, .reg .rdx, .reg .rsi, .reg .r15, .imm 0] := rfl

private theorem stable_reg (s : State) {r : Reg} (hr : r ∉ [Reg.r8, .r9, .r10, .r11, .r12, .r13, .r14]) :
    VG.Proof.X448.X86_64.Stable [.r8, .r9, .r10, .r11, .r12, .r13, .r14] s (.reg r) (s.gpr r) :=
  fun _ hg _ _ _ => by simp only [readSrc]; rw [hg r hr]

theorem a32B_ok (s : State) :
    WP isa (.block a32B) s fun t =>
      (W7 t : Int) % (2 ^ 64) ^ 7 = (W7 s + S6v s) % (2 ^ 64) ^ 7 ∧
      GKeep [.r8, .r9, .r10, .r11, .r12, .r13, .r14] s t ∧ restM t = restM s ∧ t.mem = s.mem := by
  have A : WP isa (.block a32B) s fun t => restM t = restM s := by
    irun [a32B, RegUpd.cf_setReg, RegUpd.cf_arithFlags]
    set_option linter.unusedSimpArgs false in
    simp only [restM_setReg, restM_arithFlags, restM_setFlags]
  rw [a32B_eq] at A ⊢
  refine (WP.and (VG.Proof.X448.X86_64.add_chain_ok [.r8, .r9, .r10, .r11, .r12, .r13, .r14] s .r8
    [.r9, .r10, .r11, .r12, .r13, .r14] (.reg .rax) [.reg .rbx, .reg .rcx, .reg .rdx, .reg .rsi, .reg .r15, .imm 0]
    (s.gpr .rax) [s.gpr .rbx, s.gpr .rcx, s.gpr .rdx, s.gpr .rsi, s.gpr .r15, 0] (fun _ h => h) (by decide) rfl
    (stable_reg s (by decide))
    (.cons (stable_reg s (by decide)) (.cons (stable_reg s (by decide)) (.cons (stable_reg s (by decide))
      (.cons (stable_reg s (by decide)) (.cons (stable_reg s (by decide)) (.cons (stable_imm0 _ _)
        .nil))))))) A).mono fun t ⟨⟨c', _, hv, hk⟩, hr⟩ => ?_
  rw [rv_W7, rv_W7, Nat.pow_mul] at hv
  rw [show ([Reg.r8, .r9, .r10, .r11, .r12, .r13, .r14] : List Reg).length = 7 from rfl] at hv
  refine ⟨?_, hk.1, hr, hk.2.1⟩
  have hv' : (W7 t : Int) + (2 ^ 64) ^ 7 * c'.toNat = W7 s + S6v s := by
    simp only [VG.Proof.X448.X86_64.wv, Nat.mul_zero, Nat.add_zero] at hv
    set_option linter.unusedSimpArgs false in
    simp only [S6v, val7, A32R, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceLT, ↓reduceIte,
      Nat.lt_irrefl, BitVec.toNat_zero] at hv ⊢
    exact_mod_cast hv
  rw [← hv', Int.add_mul_emod_self_left]

theorem a32C_ok (C : Cfg) {s : State} {base : Addr} {Z : Nat} (hs : WSB C s base Z) (hmo : C.mo + 48 ≤ Z) :
    WP isa (.block (a32C C)) s fun t =>
      (W7 t : Int) % (2 ^ 64) ^ 7 = (W7 s + (2 ^ 64) ^ 6 * (S32w (Wb s.mem base C.mo) 6).toNat) % (2 ^ 64) ^ 7 ∧
      GKeep [.r14, .r15] s t ∧ restM t = restM s ∧ t.mem = s.mem := by
  have l5 := ws_rw hs (o := C.mo + 40) (by omega)
  have v := wsv hs s.mem
  irun [a32C, State.load64, ea_wsm, l5, v]
  refine ⟨?_, fun r hr => ?_, ?_⟩
  · set_option linter.unusedSimpArgs false in
    simp only [W7, val7, w, W8, List.getD_cons_zero, List.getD_cons_succ, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags,
      RegUpd.gpr_setFlags, reduceCtorEq, ↓reduceIte, S32w, Wb, BitVec.toNat_add, shr_toNat]
    have := (s.gpr .r14).isLt
    push_cast
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags, hr.1, hr.2, ↓reduceIte]
  · set_option linter.unusedSimpArgs false in
    simp only [restM_setReg, restM_arithFlags, restM_setFlags]

/-- `32 m` added modulo `2^448`. -/
theorem a32_ok (C : Cfg) {s : State} {base : Addr} {Z : Nat} (hs : WSB C s base Z) (hmo : C.mo + 48 ≤ Z) :
    WP isa (.block (a32 C)) s fun t =>
      (W7 t : Int) % (2 ^ 64) ^ 7 = (W7 s + 32 * val6 fun i => (Wb s.mem base C.mo i).toNat) % (2 ^ 64) ^ 7 ∧
      GKeep (A32R ++ ([.r8, .r9, .r10, .r11, .r12, .r13, .r14] : List Reg)) s t ∧ restM t = restM s ∧
        t.mem = s.mem := by
  rw [a32_eq, WP.block_append_iff]
  refine (a32A_ok C hs hmo).mono fun t1 ⟨v1, g1, r1, m1⟩ => ?_
  rw [WP.block_append_iff]
  refine (a32B_ok t1).mono fun t2 ⟨v2, g2, r2, m2⟩ => ?_
  have hs2 : WSB C t2 base Z := hs.of (by rw [g2 .rdi (by decide), g1 .rdi (by decide)]) (restM_wr (r2.trans r1))
  refine (a32C_ok C hs2 hmo).mono fun t ⟨v, g, r, m⟩ => ⟨?_, fun x hx => ?_, r.trans (r2.trans r1), m.trans (m2.trans m1)⟩
  · have e : (S6v t1 : Int) + (2 ^ 64) ^ 6 * (S32w (Wb t2.mem base C.mo) 6).toNat =
        32 * val6 fun i => (Wb s.mem base C.mo i).toNat := by
      rw [m2, m1]
      have h := S32_val (Wb s.mem base C.mo)
      have v1' : ∀ i, i < 6 → (t1.gpr (A32R.getD i .rax)).toNat = (S32w (Wb s.mem base C.mo) i).toNat :=
        fun i hi => by rw [v1 i hi]
      simp only [S6v, val7, Nat.reduceLT, ↓reduceIte, Nat.lt_irrefl] at h ⊢
      rw [v1' 0 (by decide), v1' 1 (by decide), v1' 2 (by decide), v1' 3 (by decide), v1' 4 (by decide),
        v1' 5 (by decide)]
      have h2 := congrArg (Nat.cast (R := Int)) h
      push_cast at h2 ⊢
      rw [← h2]; ring
    have w7 : W7 t1 = W7 s := by
      simp only [W7, val7]
      rw [g1 (w 0) (by decide), g1 (w 1) (by decide), g1 (w 2) (by decide), g1 (w 3) (by decide),
        g1 (w 4) (by decide), g1 (w 5) (by decide), g1 (w 6) (by decide)]
    rw [v, ← e, ← w7, Int.add_emod, v2, ← Int.add_emod, add_assoc]
  · rw [g x fun h => hx (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> decide),
      g2 x fun h => hx (List.mem_append_right _ h), g1 x fun h => hx (List.mem_append_left _ h)]

/-! ## One reduction by `2^19` -/

theorem of_setReg' (s : State) (r : Reg) (v : BitVec 64) : (s.setReg r v).of = s.of := rfl
theorem of_setFlags' (s : State) (a b c d : Option Bool) : (s.setFlags a b c d).of = b := rfl
theorem of_arithFlags' (s : State) {w : Nat} (x : BitVec w) (c o : Bool) : (arithFlags s x c o).of = some o := rfl

def rdA (C : Cfg) : List Instr :=
  [.mov .rdx (.mem (wsm C C.minv)), .imul .rdx .r8, .alu32 .and .rdx (.imm 0x7ffff), .alu32 .xor .r15 (.reg .r15)]

theorem imul_low (a b : BitVec 64) :
    (BitVec.ofInt 64 (a.toInt * b.toInt)).toNat % 2 ^ 19 = a.toNat * b.toNat % 2 ^ 19 := by
  rw [BitVec.toNat_ofInt]
  rw [BitVec.toInt_eq_toNat_cond a, BitVec.toInt_eq_toNat_cond b]
  have := a.isLt; have := b.isLt
  have h : ∀ x y : Int, (x * y) % 2 ^ 64 % 2 ^ 19 = x * y % 2 ^ 19 := fun x y => by
    rw [Int.emod_emod_of_dvd _ (by norm_num)]
  zify
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num)), h]
  split <;> split <;> push_cast <;> ring_nf <;> omega

theorem rdA_ok (C : Cfg) {s : State} {base : Addr} {Z : Nat} (hs : WSB C s base Z) (hmi : C.minv + 8 ≤ Z) :
    WP isa (.block (rdA C)) s fun t => (t.gpr .rdx).toNat = (wsw s.mem base C.minv).toNat * (s.gpr .r8).toNat % 2 ^ 19 ∧
      t.gpr .r15 = 0 ∧ t.cf = some false ∧ t.of = some false ∧ GKeep [.rdx, .r15] s t ∧ restM t = restM s ∧
      t.mem = s.mem := by
  have l0 := ws_rw hs (o := C.minv) hmi
  have v := wsv hs s.mem
  irun [rdA, State.load64, ea_wsm, l0, v, execImul, execAlu32, readSrc32, RegUpd.cf_setReg, RegUpd.cf_arithFlags, of_setReg',
    of_arithFlags', of_setFlags']
  refine ⟨?_, by rw [BitVec.xor_self]; rfl, fun r hr => ?_, ?_⟩
  · set_option linter.unusedSimpArgs false in
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags, reduceCtorEq, ↓reduceIte,
      BitVec.toNat_setWidth, BitVec.toNat_and, show (0x7ffff : BitVec 32).toNat = 2 ^ 19 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    have := imul_low (wsw s.mem base C.minv) (s.gpr .r8)
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags, hr.1, hr.2, ↓reduceIte]
  · set_option linter.unusedSimpArgs false in
    simp only [restM_setReg, restM_arithFlags, restM_setFlags]

theorem ofNat_lo (p : Nat) : (BitVec.ofNat 64 p).toNat = p % 2 ^ 64 := BitVec.toNat_ofNat _ _

/-- One step of the row: `q m_i` added to `a` (by `CF`) and `b` (by `OF`). -/
theorem mrow_ok {s : State} {a b : Reg} (hab : a ≠ b) (ha0 : a ≠ .rax) (ha1 : a ≠ .rcx) (hb0 : b ≠ .rax)
    (hb1 : b ≠ .rcx) {mo : MemOp} {v : BitVec 64} (hv : s.load64 (s.ea mo) = some v) {c o : Bool}
    (hc : s.cf = some c) (ho : s.of = some o) :
    WP isa (.block [.mulx .rcx .rax (.mem mo), .adcx a (.reg .rax), .adox b (.reg .rcx)]) s fun t =>
      ∃ c' o' : Bool, t.cf = some c' ∧ t.of = some o' ∧
        (t.gpr a).toNat + 2 ^ 64 * c'.toNat = (s.gpr a).toNat + (s.gpr .rdx).toNat * v.toNat % 2 ^ 64 + c.toNat ∧
        (t.gpr b).toNat + 2 ^ 64 * o'.toNat = (s.gpr b).toNat + (s.gpr .rdx).toNat * v.toNat / 2 ^ 64 + o.toNat ∧
        GKeep [.rax, .rcx, a, b] s t ∧ restM t = restM s ∧ t.mem = s.mem := by
  have hba : b ≠ a := Ne.symm hab
  irun [execMulx, execAdcx, execAdox, hv, hc, ho, RegUpd.cf_setReg, RegUpd.cf_setFlags, of_setReg', of_setFlags',
    ha0, ha1, hb0, hb1, hba]
  refine ⟨_, _, rfl, rfl, ?_, ?_, fun r hr => ?_, ?_⟩
  · have h := VG.Proof.X448.X86_64.adc_carry (s.gpr a) (BitVec.ofNat 64 ((s.gpr .rdx).toNat * v.toNat)) c
    rw [ofNat_lo] at h
    simp only [hab, ↓reduceIte, ofNat_lo]
    exact h
  · have h := VG.Proof.X448.X86_64.adc_carry (s.gpr b) (BitVec.ofNat 64 ((s.gpr .rdx).toNat * v.toNat / 2 ^ 64)) o
    have hp : (s.gpr .rdx).toNat * v.toNat / 2 ^ 64 < 2 ^ 64 := by
      have := (s.gpr .rdx).isLt; have := v.isLt
      exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' ‹_› ‹_›)
    rw [ofNat_lo, Nat.mod_eq_of_lt hp] at h
    simp only [ha1.symm, ↓reduceIte, ofNat_lo, Nat.mod_eq_of_lt hp]
    exact h
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, ↓reduceIte]
  · set_option linter.unusedSimpArgs false in
    simp only [restM_setReg, restM_setFlags]

def rtail : List Instr := [.mov32 .rax (.imm 0), .adcx .r14 (.reg .rax), .adox .r15 (.reg .rax), .adcx .r15 (.reg .rax)]

theorem rtail_ok {s : State} {c o : Bool} (hc : s.cf = some c) (ho : s.of = some o) :
    WP isa (.block rtail) s fun t => ∃ c1 c2 o1 : Bool,
      (t.gpr .r14).toNat + 2 ^ 64 * c1.toNat = (s.gpr .r14).toNat + c.toNat ∧
      (t.gpr .r15).toNat + 2 ^ 64 * (o1.toNat + c2.toNat) = (s.gpr .r15).toNat + o.toNat + c1.toNat ∧
      GKeep [.rax, .r14, .r15] s t ∧ restM t = restM s ∧ t.mem = s.mem := by
  irun [rtail, execAdcx, execAdox, hc, ho, RegUpd.cf_setReg, RegUpd.cf_setFlags, of_setReg', of_setFlags']
  have h1 := VG.Proof.X448.X86_64.adc_carry (s.gpr .r14) 0 c
  have h2 := VG.Proof.X448.X86_64.adc_carry (s.gpr .r15) 0 o
  have h3 := VG.Proof.X448.X86_64.adc_carry (s.gpr .r15 + 0 + (BitVec.ofBool o).setWidth 64) 0
    (decide (2 ^ 64 ≤ (s.gpr .r14).toNat + (0 : BitVec 64).toNat + c.toNat))
  refine ⟨decide (2 ^ 64 ≤ (s.gpr .r14).toNat + (0 : BitVec 64).toNat + c.toNat),
    decide (2 ^ 64 ≤ (s.gpr .r15 + 0 + (BitVec.ofBool o).setWidth 64).toNat + (0 : BitVec 64).toNat +
      (decide (2 ^ 64 ≤ (s.gpr .r14).toNat + (0 : BitVec 64).toNat + c.toNat)).toNat),
    decide (2 ^ 64 ≤ (s.gpr .r15).toNat + (0 : BitVec 64).toNat + o.toNat), ?_, ?_, fun r hr => ?_, ?_⟩
  · simp only [show (0 : BitVec 64).toNat = 0 from rfl] at h1 ⊢
    omega
  · simp only [show (0 : BitVec 64).toNat = 0 from rfl] at h1 h2 h3 ⊢
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    set_option linter.unusedSimpArgs false in
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, State.setReg32, hr.1, hr.2.1, hr.2.2, ↓reduceIte]
  · set_option linter.unusedSimpArgs false in
    simp only [restM_setReg, restM_setFlags, State.setReg32]

theorem ld_wsm {C : Cfg} {s : State} {base : Addr} {Z : Nat} (hs : WSB C s base Z) {o : Nat} (ho : o + 8 ≤ Z) :
    s.load64 (s.ea (wsm C o)) = some (wsw s.mem base o) := by
  rw [ea_wsm]; simp only [State.load64, ws_rw hs ho, ite_true, wsv hs]

def rrow (C : Cfg) (i : Nat) (a b : Reg) : List Instr :=
  [.mulx .rcx .rax (.mem (wsm C (C.mo + 8 * i))), .adcx a (.reg .rax), .adox b (.reg .rcx)]

def rows (C : Cfg) : List Instr :=
  rrow C 0 .r8 .r9 ++ (rrow C 1 .r9 .r10 ++ (rrow C 2 .r10 .r11 ++ (rrow C 3 .r11 .r12 ++ (rrow C 4 .r12 .r13 ++
    rrow C 5 .r13 .r14))))

theorem restM_gk {s t : State} (hr : restM t = restM s) : t.wr = s.wr := restM_wr hr

/-- The row: `q m` added to the seven words, its carries `CF` at word 6 and `OF` at word 7. -/
theorem rows_ok (C : Cfg) {s : State} {base : Addr} {Z : Nat} (hs : WSB C s base Z) (hmo : C.mo + 48 ≤ Z)
    (hcf : s.cf = some false) (hof : s.of = some false) :
    WP isa (.block (rows C)) s fun t => ∃ c o : Bool, t.cf = some c ∧ t.of = some o ∧
      W7 t + (2 ^ 64) ^ 6 * c.toNat + (2 ^ 64) ^ 7 * o.toNat =
        W7 s + (s.gpr .rdx).toNat * val6 (fun i => (Wb s.mem base C.mo i).toNat) ∧
      GKeep [.rax, .rcx, .r8, .r9, .r10, .r11, .r12, .r13, .r14] s t ∧ restM t = restM s ∧ t.mem = s.mem := by
  simp only [rows]
  rw [WP.block_append_iff]
  refine (mrow_ok (a := .r8) (b := .r9) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ld_wsm hs (by omega)) hcf hof).mono fun t1 ⟨c1, o1, f1, g1, e1a, e1b, k1, r1, m1⟩ => ?_
  have hs1 := hs.of (k1 .rdi (by decide)) (restM_wr r1)
  rw [WP.block_append_iff]
  refine (mrow_ok (a := .r9) (b := .r10) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ld_wsm hs1 (o := C.mo + 8 * 1) (by omega)) f1 g1).mono fun t2 ⟨c2, o2, f2, g2, e2a, e2b, k2, r2, m2⟩ => ?_
  have hs2 := hs1.of (k2 .rdi (by decide)) (restM_wr r2)
  rw [WP.block_append_iff]
  refine (mrow_ok (a := .r10) (b := .r11) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ld_wsm hs2 (o := C.mo + 8 * 2) (by omega)) f2 g2).mono fun t3 ⟨c3, o3, f3, g3, e3a, e3b, k3, r3, m3⟩ => ?_
  have hs3 := hs2.of (k3 .rdi (by decide)) (restM_wr r3)
  rw [WP.block_append_iff]
  refine (mrow_ok (a := .r11) (b := .r12) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ld_wsm hs3 (o := C.mo + 8 * 3) (by omega)) f3 g3).mono fun t4 ⟨c4, o4, f4, g4, e4a, e4b, k4, r4, m4⟩ => ?_
  have hs4 := hs3.of (k4 .rdi (by decide)) (restM_wr r4)
  rw [WP.block_append_iff]
  refine (mrow_ok (a := .r12) (b := .r13) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ld_wsm hs4 (o := C.mo + 8 * 4) (by omega)) f4 g4).mono fun t5 ⟨c5, o5, f5, g5, e5a, e5b, k5, r5, m5⟩ => ?_
  have hs5 := hs4.of (k5 .rdi (by decide)) (restM_wr r5)
  refine (mrow_ok (a := .r13) (b := .r14) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ld_wsm hs5 (o := C.mo + 8 * 5) (by omega)) f5 g5).mono fun t ⟨c6, o6, f6, g6, e6a, e6b, k6, r6, m6⟩ => ?_
  refine ⟨c6, o6, f6, g6, ?_, fun r hr => ?_, r6.trans (r5.trans (r4.trans (r3.trans (r2.trans r1)))),
    m6.trans (m5.trans (m4.trans (m3.trans (m2.trans m1))))⟩
  · -- the memory and `rdx` along the row
    have em : ∀ o, wsw t5.mem base o = wsw s.mem base o := fun o => by rw [m5, m4, m3, m2, m1]
    have q5 : t5.gpr .rdx = s.gpr .rdx := by
      rw [k5 .rdx (by decide), k4 .rdx (by decide), k3 .rdx (by decide), k2 .rdx (by decide), k1 .rdx (by decide)]
    have q4 : t4.gpr .rdx = s.gpr .rdx := by
      rw [k4 .rdx (by decide), k3 .rdx (by decide), k2 .rdx (by decide), k1 .rdx (by decide)]
    have q3 : t3.gpr .rdx = s.gpr .rdx := by rw [k3 .rdx (by decide), k2 .rdx (by decide), k1 .rdx (by decide)]
    have q2 : t2.gpr .rdx = s.gpr .rdx := by rw [k2 .rdx (by decide), k1 .rdx (by decide)]
    have q1 : t1.gpr .rdx = s.gpr .rdx := k1 .rdx (by decide)
    rw [q1, m1] at e2a e2b
    rw [q2, m2, m1] at e3a e3b
    rw [q3, m3, m2, m1] at e4a e4b
    rw [q4, m4, m3, m2, m1] at e5a e5b
    rw [q5, m5, m4, m3, m2, m1] at e6a e6b
    -- the registers each row leaves
    have x8 : t.gpr .r8 = t1.gpr .r8 := by
      rw [k6 .r8 (by decide), k5 .r8 (by decide), k4 .r8 (by decide), k3 .r8 (by decide), k2 .r8 (by decide)]
    have x9 : t.gpr .r9 = t2.gpr .r9 := by
      rw [k6 .r9 (by decide), k5 .r9 (by decide), k4 .r9 (by decide), k3 .r9 (by decide)]
    have x10 : t.gpr .r10 = t3.gpr .r10 := by rw [k6 .r10 (by decide), k5 .r10 (by decide), k4 .r10 (by decide)]
    have x11 : t.gpr .r11 = t4.gpr .r11 := by rw [k6 .r11 (by decide), k5 .r11 (by decide)]
    have x12 : t.gpr .r12 = t5.gpr .r12 := k6 .r12 (by decide)
    have z10 : t1.gpr .r10 = s.gpr .r10 := k1 .r10 (by decide)
    have z11 : t2.gpr .r11 = s.gpr .r11 := by rw [k2 .r11 (by decide), k1 .r11 (by decide)]
    have z12 : t3.gpr .r12 = s.gpr .r12 := by rw [k3 .r12 (by decide), k2 .r12 (by decide), k1 .r12 (by decide)]
    have z13 : t4.gpr .r13 = s.gpr .r13 := by
      rw [k4 .r13 (by decide), k3 .r13 (by decide), k2 .r13 (by decide), k1 .r13 (by decide)]
    have z14 : t5.gpr .r14 = s.gpr .r14 := by
      rw [k5 .r14 (by decide), k4 .r14 (by decide), k3 .r14 (by decide), k2 .r14 (by decide), k1 .r14 (by decide)]
    rw [z10] at e2b
    rw [z11] at e3b
    rw [z12] at e4b
    rw [z13] at e5b
    rw [z14] at e6b
    have hq : (s.gpr .rdx).toNat * val6 (fun i => (Wb s.mem base C.mo i).toNat) =
        (s.gpr .rdx).toNat * (wsw s.mem base (C.mo + 8 * 0)).toNat +
        2 ^ 64 * ((s.gpr .rdx).toNat * (wsw s.mem base (C.mo + 8 * 1)).toNat +
        2 ^ 64 * ((s.gpr .rdx).toNat * (wsw s.mem base (C.mo + 8 * 2)).toNat +
        2 ^ 64 * ((s.gpr .rdx).toNat * (wsw s.mem base (C.mo + 8 * 3)).toNat +
        2 ^ 64 * ((s.gpr .rdx).toNat * (wsw s.mem base (C.mo + 8 * 4)).toNat +
        2 ^ 64 * ((s.gpr .rdx).toNat * (wsw s.mem base (C.mo + 8 * 5)).toNat))))) := by
      simp only [val6, Wb]; ring
    rw [hq]
    simp only [W7, val7, w, W8, List.getD_cons_zero, List.getD_cons_succ, x8, x9, x10, x11, x12]
    generalize (s.gpr .rdx).toNat * (wsw s.mem base (C.mo + 8 * 0)).toNat = P0 at *
    generalize (s.gpr .rdx).toNat * (wsw s.mem base (C.mo + 8 * 1)).toNat = P1 at *
    generalize (s.gpr .rdx).toNat * (wsw s.mem base (C.mo + 8 * 2)).toNat = P2 at *
    generalize (s.gpr .rdx).toNat * (wsw s.mem base (C.mo + 8 * 3)).toNat = P3 at *
    generalize (s.gpr .rdx).toNat * (wsw s.mem base (C.mo + 8 * 4)).toNat = P4 at *
    generalize (s.gpr .rdx).toNat * (wsw s.mem base (C.mo + 8 * 5)).toNat = P5 at *
    simp only [Bool.toNat_false] at e1a e1b
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hr
    rw [k6 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h0, h1, h7, h8⟩),
      k5 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h0, h1, h6, h7⟩),
      k4 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h0, h1, h5, h6⟩),
      k3 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h0, h1, h4, h5⟩),
      k2 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h0, h1, h3, h4⟩),
      k1 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h0, h1, h2, h3⟩)]

def shl7 : List Instr :=
  [.shld .r15 .r14 45, .shld .r14 .r13 45, .shld .r13 .r12 45, .shld .r12 .r11 45, .shld .r11 .r10 45,
    .shld .r10 .r9 45, .shld .r9 .r8 45]

theorem rdc_eq (C : Cfg) : rdc C = rdA C ++ (rows C ++ (rtail ++ shl7)) := rfl

/-- The seven words of `r9`–`r15`. -/
def W7h (s : State) : Nat := val7 fun i => (s.gpr (w (i + 1))).toNat

/-- Eight words as a number. -/
def W8v (s : State) : Nat := W7 s + (2 ^ 64) ^ 7 * (s.gpr .r15).toNat

theorem shl7_ok (s : State) :
    WP isa (.block shl7) s fun t => W7h t = W8v s / 2 ^ 19 % (2 ^ 64) ^ 7 ∧
      GKeep [.r9, .r10, .r11, .r12, .r13, .r14, .r15] s t ∧ restM t = restM s ∧ t.mem = s.mem := by
  irun [shl7, execShld]
  refine ⟨?_, fun r hr => ?_, ?_⟩
  · have e : ∀ a b : BitVec 64, (a <<< 45 ||| b >>> (64 - 45)).toNat = a.toNat * 2 ^ 45 % 2 ^ 64 + b.toNat / 2 ^ 19 :=
      fun a b => by
        have := b.isLt
        rw [or_disj _ _ 45 (by rw [shr_toNat]; omega) (by rw [shl_toNat]; exact ⟨a.toNat % 2 ^ 19, by omega⟩),
          shl_toNat, shr_toNat]
    set_option linter.unusedSimpArgs false in
    simp only [W7h, W8v, W7, val7, w, W8, List.getD_cons_zero, List.getD_cons_succ, RegUpd.gpr_setReg,
      RegUpd.gpr_setFlags, reduceCtorEq, ↓reduceIte, Nat.reduceAdd, e]
    have := (s.gpr .r8).isLt; have := (s.gpr .r9).isLt; have := (s.gpr .r10).isLt; have := (s.gpr .r11).isLt
    have := (s.gpr .r12).isLt; have := (s.gpr .r13).isLt; have := (s.gpr .r14).isLt; have := (s.gpr .r15).isLt
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, h0, h1, h2, h3, h4, h5, h6, ↓reduceIte]
  · set_option linter.unusedSimpArgs false in
    simp only [restM_setReg, restM_setFlags]

theorem W7_lt (s : State) : W7 s < (2 ^ 64) ^ 7 := by
  have := (s.gpr .r8).isLt; have := (s.gpr .r9).isLt; have := (s.gpr .r10).isLt; have := (s.gpr .r11).isLt
  have := (s.gpr .r12).isLt; have := (s.gpr .r13).isLt; have := (s.gpr .r14).isLt
  simp only [W7, val7, w, W8, List.getD_cons_zero, List.getD_cons_succ]
  omega

theorem val6_lt (m : Nat → BitVec 64) : val6 (fun i => (m i).toNat) < (2 ^ 64) ^ 6 := by
  have := (m 0).isLt; have := (m 1).isLt; have := (m 2).isLt; have := (m 3).isLt; have := (m 4).isLt
  have := (m 5).isLt
  simp only [val6]
  omega

/-- One reduction by `2^19`: `(T + q m) / 2^19`, `q = minv T mod 2^19`, into `r9`–`r15`. -/
theorem rdc_ok (C : Cfg) {s : State} {base : Addr} {Z : Nat} (hs : WSB C s base Z) (hmo : C.mo + 48 ≤ Z)
    (hmi : C.minv + 8 ≤ Z) :
    WP isa (.block (rdc C)) s fun t =>
      W7h t = (W7 s + (wsw s.mem base C.minv).toNat * (s.gpr .r8).toNat % 2 ^ 19 *
        val6 (fun i => (Wb s.mem base C.mo i).toNat)) / 2 ^ 19 ∧
      GKeep [.rax, .rcx, .rdx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] s t ∧ restM t = restM s ∧
      t.mem = s.mem := by
  rw [rdc_eq, WP.block_append_iff]
  refine (rdA_ok C hs hmi).mono fun t1 ⟨q1, z1, cf1, of1, g1, r1, m1⟩ => ?_
  have hs1 := hs.of (g1 .rdi (by decide)) (restM_wr r1)
  rw [WP.block_append_iff]
  refine (rows_ok C hs1 hmo cf1 of1).mono fun t2 ⟨c, o, cf2, of2, e2, g2, r2, m2⟩ => ?_
  rw [WP.block_append_iff]
  refine (rtail_ok cf2 of2).mono fun t3 ⟨c1, c2, o1, e3a, e3b, g3, r3, m3⟩ => ?_
  refine (shl7_ok t3).mono fun t ⟨e4, g4, r4, m4⟩ => ⟨?_, fun r hr => ?_, r4.trans (r3.trans (r2.trans r1)),
    m4.trans (m3.trans (m2.trans m1))⟩
  · rw [e4]
    have w1 : W7 t1 = W7 s := by
      simp only [W7, val7, w, W8, List.getD_cons_zero, List.getD_cons_succ]
      rw [g1 .r8 (by decide), g1 .r9 (by decide), g1 .r10 (by decide), g1 .r11 (by decide), g1 .r12 (by decide),
        g1 .r13 (by decide), g1 .r14 (by decide)]
    rw [w1, m1, q1] at e2
    have z15 : t2.gpr .r15 = 0 := by rw [g2 .r15 (by decide), z1]
    rw [z15, show (0 : BitVec 64).toNat = 0 from rfl] at e3b
    have w3 : W7 t3 + (2 ^ 64) ^ 6 * (t2.gpr .r14).toNat = W7 t2 + (2 ^ 64) ^ 6 * (t3.gpr .r14).toNat := by
      simp only [W7, val7, w, W8, List.getD_cons_zero, List.getD_cons_succ]
      rw [g3 .r8 (by decide), g3 .r9 (by decide), g3 .r10 (by decide), g3 .r11 (by decide), g3 .r12 (by decide),
        g3 .r13 (by decide)]
      ring
    have hT := W7_lt s
    have hM := val6_lt (Wb s.mem base C.mo)
    have hq : (wsw s.mem base C.minv).toNat * (s.gpr .r8).toNat % 2 ^ 19 < 2 ^ 19 := Nat.mod_lt _ (by norm_num)
    have hP := Nat.mul_lt_mul'' hq hM
    have h8 := W7_lt t3
    have h15 := (t3.gpr .r15).isLt
    simp only [W8v]
    generalize (wsw s.mem base C.minv).toNat * (s.gpr .r8).toNat % 2 ^ 19 *
      val6 (fun i => (Wb s.mem base C.mo i).toNat) = P at *
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hr
    rw [g4 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h4, h5, h6, h7, h8, h9, h10⟩),
      g3 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h0, h9, h10⟩),
      g2 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h0, h1, h3, h4, h5, h6, h7, h8, h9⟩),
      g1 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h2, h10⟩)]

/-! ## The conditional subtraction and the result's stores -/

theorem ws_wr {C : Cfg} {s : State} {base : Addr} {Z : Nat} (hs : WSB C s base Z) {o : Nat}
    (ho : o + 8 ≤ Z) : InRegions s.wr (s.gpr .rdi + BitVec.ofInt 64 ((o : Int) - (C.fb : Int))) 8 := by
  rw [hs.rdi, wsa]
  exact ⟨_, hs.wr, Offset.contains_base base ho (by have := hs.nowrap; omega)⟩

theorem ea_ws {C : Cfg} {s : State} {base : Addr} {Z : Nat} (hs : WSB C s base Z) (o : Nat) :
    s.gpr .rdi + BitVec.ofInt 64 ((o : Int) - (C.fb : Int)) = VG.Proof.Mont.off base o := by
  rw [hs.rdi, wsa]

/-- One word of the result: `r` (or `a`, when `CF`) to `[o]`. -/
theorem cst_ok (C : Cfg) {s : State} {base : Addr} {Z : Nat} (hs : WSB C s base Z) {r a : Reg} {o : Nat}
    (hr : Reg.rdi ≠ r) (ho : o + 8 ≤ Z) {c : Bool} (hc : s.cf = some c) :
    WP isa (.block [.cmov .b r (.reg a), .store (wsm C o) r]) s fun t =>
      t.gpr r = (if c then s.gpr a else s.gpr r) ∧
      t.mem = s.mem.writeW (VG.Proof.Mont.off base o) (if c then s.gpr a else s.gpr r) ∧
      GKeep [r] s t ∧ t.cf = s.cf ∧ restM t = restM s := by
  have hw := ws_wr hs ho
  cases c
  · irun [execCmov, eval, readSrc, hc, State.store64, ea_wsm, hw]
    exact ⟨by rw [ea_ws hs], fun _ _ => rfl, rfl⟩
  · irun [execCmov, eval, readSrc, hc, State.store64, ea_wsm, RegUpd.gpr_setReg, hr, hw]
    refine ⟨by rw [ea_ws hs], fun r' hr' => ?_, hc, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    exact RegUpd.gpr_setReg_of_ne (s := s) _ hr'

def R7 : List Reg := [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r15]

/-- The seven words of `rax`, `rbx`, `rcx`, `rdx`, `rsi`, `r8`, `r15`. -/
def D7 (s : State) : Nat := val7 fun i => (s.gpr (R7.getD i .rax)).toNat

def csA : List Instr :=
  [.mov .rax (.reg .r9), .mov .rbx (.reg .r10), .mov .rcx (.reg .r11), .mov .rdx (.reg .r12),
    .mov .rsi (.reg .r13), .mov .r8 (.reg .r14)]

def csB (C : Cfg) : List Instr :=
  [.alu .sub .rax (.mem (wsm C (C.mo + 8 * 0))), .alu .sbb .rbx (.mem (wsm C (C.mo + 8 * 1))),
    .alu .sbb .rcx (.mem (wsm C (C.mo + 8 * 2))), .alu .sbb .rdx (.mem (wsm C (C.mo + 8 * 3))),
    .alu .sbb .rsi (.mem (wsm C (C.mo + 8 * 4))), .alu .sbb .r8 (.mem (wsm C (C.mo + 8 * 5))),
    .alu .sbb .r15 (.imm 0)]

def csC (C : Cfg) : List Instr :=
  [.cmov .b .rax (.reg .r9), .store (wsm C (C.out + 8 * 0)) .rax,
    .cmov .b .rbx (.reg .r10), .store (wsm C (C.out + 8 * 1)) .rbx,
    .cmov .b .rcx (.reg .r11), .store (wsm C (C.out + 8 * 2)) .rcx,
    .cmov .b .rdx (.reg .r12), .store (wsm C (C.out + 8 * 3)) .rdx,
    .cmov .b .rsi (.reg .r13), .store (wsm C (C.out + 8 * 4)) .rsi,
    .cmov .b .r8 (.reg .r14), .store (wsm C (C.out + 8 * 5)) .r8]

theorem csc_eq (C : Cfg) : csc C = csA ++ (csB C ++ csC C) := rfl

theorem csA_ok (s : State) :
    WP isa (.block csA) s fun t => D7 t = W7h s ∧ GKeep [.rax, .rbx, .rcx, .rdx, .rsi, .r8] s t ∧
      restM t = restM s ∧ t.mem = s.mem := by
  irun [csA]
  refine ⟨?_, fun r hr => ?_, rfl⟩
  · simp only [D7, W7h, val7, R7, w, W8, List.getD_cons_zero, List.getD_cons_succ, RegUpd.gpr_setReg,
      reduceCtorEq, ↓reduceIte]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hr
    simp only [RegUpd.gpr_setReg, h0, h1, h2, h3, h4, h5, ↓reduceIte]

private theorem stable_ws (C : Cfg) {s : State} {base : Addr} {Z : Nat} (hs : WSB C s base Z) {o : Nat}
    (ho : o + 8 ≤ Z) : VG.Proof.X448.X86_64.Stable R7 s (.mem (wsm C o)) (wsw s.mem base o) :=
  fun t hg hm _ hw => by
    have ht := hs.of (hg .rdi (by decide)) hw
    simp only [readSrc]
    rw [ld_wsm ht ho, hm]

private theorem rv_D7 (s : State) :
    VG.Proof.X448.X86_64.rv s [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r15] = D7 s := by
  simp only [VG.Proof.X448.X86_64.rv, D7, val7, R7, List.getD_cons_zero, List.getD_cons_succ, Nat.mul_zero,
    Nat.add_zero]

private theorem csB_eq (C : Cfg) : csB C = VG.Impl.X448.X86_64.chain .sub .sbb R7
    [.mem (wsm C (C.mo + 8 * 0)), .mem (wsm C (C.mo + 8 * 1)), .mem (wsm C (C.mo + 8 * 2)),
      .mem (wsm C (C.mo + 8 * 3)), .mem (wsm C (C.mo + 8 * 4)), .mem (wsm C (C.mo + 8 * 5)), .imm 0] := rfl

theorem csB_ok (C : Cfg) {s : State} {base : Addr} {Z : Nat} (hs : WSB C s base Z) (hmo : C.mo + 48 ≤ Z) :
    WP isa (.block (csB C)) s fun t => ∃ c : Bool, t.cf = some c ∧
      D7 t + val6 (fun i => (Wb s.mem base C.mo i).toNat) = D7 s + (2 ^ 64) ^ 7 * c.toNat ∧
      GKeep R7 s t ∧ restM t = restM s ∧ t.mem = s.mem := by
  have A : WP isa (.block (csB C)) s fun t => restM t = restM s := by
    have l0 := ws_rw hs (o := C.mo + 8 * 0) (by omega)
    have l1 := ws_rw hs (o := C.mo + 8 * 1) (by omega)
    have l2 := ws_rw hs (o := C.mo + 8 * 2) (by omega)
    have l3 := ws_rw hs (o := C.mo + 8 * 3) (by omega)
    have l4 := ws_rw hs (o := C.mo + 8 * 4) (by omega)
    have l5 := ws_rw hs (o := C.mo + 8 * 5) (by omega)
    irun [csB, State.load64, ea_wsm, l0, l1, l2, l3, l4, l5, RegUpd.cf_setReg, RegUpd.cf_arithFlags]
    set_option linter.unusedSimpArgs false in
    simp only [restM_setReg, restM_arithFlags, restM_setFlags]
  rw [csB_eq] at A ⊢
  refine (WP.and (VG.Proof.X448.X86_64.sub_chain_ok R7 s .rax [.rbx, .rcx, .rdx, .rsi, .r8, .r15]
    (.mem (wsm C (C.mo + 8 * 0))) [.mem (wsm C (C.mo + 8 * 1)), .mem (wsm C (C.mo + 8 * 2)),
      .mem (wsm C (C.mo + 8 * 3)), .mem (wsm C (C.mo + 8 * 4)), .mem (wsm C (C.mo + 8 * 5)), .imm 0]
    (wsw s.mem base (C.mo + 8 * 0)) [wsw s.mem base (C.mo + 8 * 1), wsw s.mem base (C.mo + 8 * 2),
      wsw s.mem base (C.mo + 8 * 3), wsw s.mem base (C.mo + 8 * 4), wsw s.mem base (C.mo + 8 * 5), 0]
    (fun _ h => h) (by decide) rfl (stable_ws C hs (by omega))
    (.cons (stable_ws C hs (by omega)) (.cons (stable_ws C hs (by omega)) (.cons (stable_ws C hs (by omega))
      (.cons (stable_ws C hs (by omega)) (.cons (stable_ws C hs (by omega)) (.cons (stable_imm0 _ _) .nil)))))))
    A).mono fun t ⟨⟨c', hc, hv, hk⟩, hr⟩ => ?_
  rw [rv_D7, rv_D7, Nat.pow_mul] at hv
  rw [show (Reg.rax :: [Reg.rbx, .rcx, .rdx, .rsi, .r8, .r15]).length = 7 from rfl] at hv
  refine ⟨c', hc, ?_, hk.1, hr, hk.2.1⟩
  simp only [VG.Proof.X448.X86_64.wv, show (0 : BitVec 64).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero] at hv
  simp only [val6, Wb]
  omega

/-- Words `vs` written from `o` on. -/
def wrs (m : Mem) (base : Addr) (o : Nat) : List (BitVec 64) → Mem
  | [] => m
  | v :: vs => wrs (m.writeW (VG.Proof.Mont.off base o) v) base (o + 8) vs

/-- The value of words, lowest first. -/
def lv : List (BitVec 64) → Nat
  | [] => 0
  | v :: vs => v.toNat + 2 ^ 64 * lv vs

theorem wrs_outside (base : Addr) : ∀ (vs : List (BitVec 64)) (m : Mem) (o : Nat), o + 8 * vs.length ≤ 2 ^ 64 →
    VG.Proof.Mont.Outside base o (8 * vs.length) m (wrs m base o vs)
  | [], m, o, _ => VG.Proof.Mont.Outside.refl base o _ m
  | v :: vs, m, o, h => by
    simp only [List.length_cons] at h
    have h1 := VG.Proof.Mont.writeW_outside m base v (d := o) (by omega)
    have h2 := wrs_outside base vs (m.writeW (VG.Proof.Mont.off base o) v) (o + 8) (by omega)
    simp only [wrs, List.length_cons]
    exact (h1.mono (by omega) (by omega)).trans (h2.mono (by omega) (by omega))

theorem wrs_val (base : Addr) : ∀ (vs : List (BitVec 64)) (m : Mem) (o : Nat), o + 8 * vs.length ≤ 2 ^ 64 →
    VG.Proof.Mont.wordsVal (wrs m base o vs) base o vs.length = lv vs
  | [], _, _, _ => rfl
  | v :: vs, m, o, h => by
    simp only [List.length_cons] at h
    simp only [wrs, List.length_cons, VG.Proof.Mont.wordsVal, lv]
    rw [wrs_val base vs _ (o + 8) (by omega),
      (wrs_outside base vs (m.writeW (VG.Proof.Mont.off base o) v) (o + 8) (by omega)).word (d := o)
        (Or.inl (by omega)) (by omega), VG.Proof.Mont.word_writeW_self]

/-- The six words of the result stored: `r9`–`r14` if `CF`, else `rax`–`r8`. -/
def sel (s : State) (c : Bool) : List (BitVec 64) :=
  [if c then s.gpr .r9 else s.gpr .rax, if c then s.gpr .r10 else s.gpr .rbx,
    if c then s.gpr .r11 else s.gpr .rcx, if c then s.gpr .r12 else s.gpr .rdx,
    if c then s.gpr .r13 else s.gpr .rsi, if c then s.gpr .r14 else s.gpr .r8]

theorem csC_ok (C : Cfg) {s : State} {base : Addr} {Z : Nat} (hs : WSB C s base Z) (hout : C.out + 48 ≤ Z)
    {c : Bool} (hc : s.cf = some c) :
    WP isa (.block (csC C)) s fun t => t.mem = wrs s.mem base C.out (sel s c) ∧
      GKeep [.rax, .rbx, .rcx, .rdx, .rsi, .r8] s t ∧ restM t = restM s := by
  simp only [csC]
  rw [show ∀ (a b : Instr) l, a :: b :: l = [a, b] ++ l from fun _ _ _ => rfl, WP.block_append_iff]
  refine (cst_ok C hs (r := .rax) (a := .r9) (by decide) (by omega) hc).mono fun t1 ⟨e1, m1, g1, c1, r1⟩ => ?_
  have hs1 := hs.of (g1 .rdi (by decide)) (restM_wr r1)
  rw [show ∀ (a b : Instr) l, a :: b :: l = [a, b] ++ l from fun _ _ _ => rfl, WP.block_append_iff]
  refine (cst_ok C hs1 (r := .rbx) (a := .r10) (by decide) (by omega) (c1.trans hc)).mono
    fun t2 ⟨e2, m2, g2, c2, r2⟩ => ?_
  have hs2 := hs1.of (g2 .rdi (by decide)) (restM_wr r2)
  rw [show ∀ (a b : Instr) l, a :: b :: l = [a, b] ++ l from fun _ _ _ => rfl, WP.block_append_iff]
  refine (cst_ok C hs2 (r := .rcx) (a := .r11) (by decide) (by omega) (c2.trans (c1.trans hc))).mono
    fun t3 ⟨e3, m3, g3, c3, r3⟩ => ?_
  have hs3 := hs2.of (g3 .rdi (by decide)) (restM_wr r3)
  rw [show ∀ (a b : Instr) l, a :: b :: l = [a, b] ++ l from fun _ _ _ => rfl, WP.block_append_iff]
  refine (cst_ok C hs3 (r := .rdx) (a := .r12) (by decide) (by omega) (c3.trans (c2.trans (c1.trans hc)))).mono
    fun t4 ⟨e4, m4, g4, c4, r4⟩ => ?_
  have hs4 := hs3.of (g4 .rdi (by decide)) (restM_wr r4)
  rw [show ∀ (a b : Instr) l, a :: b :: l = [a, b] ++ l from fun _ _ _ => rfl, WP.block_append_iff]
  refine (cst_ok C hs4 (r := .rsi) (a := .r13) (by decide) (by omega)
    (c4.trans (c3.trans (c2.trans (c1.trans hc))))).mono fun t5 ⟨e5, m5, g5, c5, r5⟩ => ?_
  have hs5 := hs4.of (g5 .rdi (by decide)) (restM_wr r5)
  refine (cst_ok C hs5 (r := .r8) (a := .r14) (by decide) (by omega)
    (c5.trans (c4.trans (c3.trans (c2.trans (c1.trans hc)))))).mono fun t ⟨e6, m6, g6, c6, r6⟩ => ?_
  have k1 : ∀ r, r ∉ [Reg.rax] → t1.gpr r = s.gpr r := g1
  have k2 : ∀ r, r ∉ [Reg.rax, .rbx] → t2.gpr r = s.gpr r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [g2 r (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hr.2), k1 r (by simp [hr.1])]
  have k3 : ∀ r, r ∉ [Reg.rax, .rbx, .rcx] → t3.gpr r = s.gpr r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [g3 r (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hr.2.2),
      k2 r (by simp [hr.1, hr.2.1])]
  have k4 : ∀ r, r ∉ [Reg.rax, .rbx, .rcx, .rdx] → t4.gpr r = s.gpr r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [g4 r (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hr.2.2.2),
      k3 r (by simp [hr.1, hr.2.1, hr.2.2.1])]
  have k5 : ∀ r, r ∉ [Reg.rax, .rbx, .rcx, .rdx, .rsi] → t5.gpr r = s.gpr r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [g5 r (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hr.2.2.2.2),
      k4 r (by simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1])]
  refine ⟨?_, fun r hr => ?_, r6.trans (r5.trans (r4.trans (r3.trans (r2.trans r1))))⟩
  · rw [m6, m5, m4, m3, m2, m1, k5 .r14 (by decide), k5 .r8 (by decide), k4 .r13 (by decide),
      k4 .rsi (by decide), k3 .r12 (by decide), k3 .rdx (by decide), k2 .r11 (by decide), k2 .rcx (by decide),
      k1 .r10 (by decide), k1 .rbx (by decide)]
    simp only [sel, wrs]
    rw [show C.out + 8 * 0 = C.out by omega, show C.out + 8 * 1 = C.out + 8 by omega,
      show C.out + 8 * 2 = C.out + 8 + 8 by omega, show C.out + 8 * 3 = C.out + 8 + 8 + 8 by omega,
      show C.out + 8 * 4 = C.out + 8 + 8 + 8 + 8 by omega, show C.out + 8 * 5 = C.out + 8 + 8 + 8 + 8 + 8 by omega]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [g6 r (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hr.2.2.2.2.2),
      k5 r (by simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1])]

theorem D7_split (s : State) : D7 s = lv (sel s false) + (2 ^ 64) ^ 6 * (s.gpr .r15).toNat := by
  simp only [D7, val7, lv, sel, R7, List.getD_cons_zero, List.getD_cons_succ, Bool.false_eq_true, ↓reduceIte]
  ring

theorem W7h_split (s : State) : W7h s = lv (sel s true) + (2 ^ 64) ^ 6 * (s.gpr .r15).toNat := by
  simp only [W7h, val7, lv, sel, w, W8, List.getD_cons_zero, List.getD_cons_succ, ↓reduceIte]
  ring

theorem lv_lt6 (s : State) (c : Bool) : lv (sel s c) < (2 ^ 64) ^ 6 := by
  have := (s.gpr .rax).isLt; have := (s.gpr .rbx).isLt; have := (s.gpr .rcx).isLt
  have := (s.gpr .rdx).isLt; have := (s.gpr .rsi).isLt; have := (s.gpr .r8).isLt
  have := (s.gpr .r9).isLt; have := (s.gpr .r10).isLt; have := (s.gpr .r11).isLt
  have := (s.gpr .r12).isLt; have := (s.gpr .r13).isLt; have := (s.gpr .r14).isLt
  cases c <;> simp only [lv, sel, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- The conditional subtraction: `W mod m` to `[out]`, for `W < 2 m`. -/
theorem csc_ok (C : Cfg) {s : State} {base : Addr} {Z : Nat} (hs : WSB C s base Z) (hmo : C.mo + 48 ≤ Z)
    (hout : C.out + 48 ≤ Z) (hW : W7h s < 2 * val6 (fun i => (Wb s.mem base C.mo i).toNat)) :
    WP isa (.block (csc C)) s fun t =>
      VG.Proof.Mont.wordsVal t.mem base C.out 6 = W7h s % val6 (fun i => (Wb s.mem base C.mo i).toNat) ∧
      VG.Proof.Mont.Outside base C.out 48 s.mem t.mem ∧
      GKeep [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r15] s t ∧ restM t = restM s := by
  have hz : C.out + 48 ≤ 2 ^ 64 := by have := hs.nowrap; omega
  rw [csc_eq, WP.block_append_iff]
  refine (csA_ok s).mono fun t1 ⟨d1, g1, r1, m1⟩ => ?_
  have hs1 := hs.of (g1 .rdi (by decide)) (restM_wr r1)
  rw [WP.block_append_iff]
  refine (csB_ok C hs1 hmo).mono fun t2 ⟨c, hc, d2, g2, r2, m2⟩ => ?_
  have hs2 := hs1.of (g2 .rdi (by decide)) (restM_wr r2)
  refine (csC_ok C hs2 hout hc).mono fun t ⟨m3, g3, r3⟩ => ⟨?_, ?_, fun r hr => ?_, r3.trans (r2.trans r1)⟩
  · have hl : C.out + 8 * (sel t2 c).length ≤ 2 ^ 64 := by
      simp only [sel, List.length_cons, List.length_nil]; omega
    rw [m3, show (6 : Nat) = (sel t2 c).length from rfl, wrs_val base _ _ _ hl]
    rw [m1] at d2
    have hM := val6_lt (Wb s.mem base C.mo)
    have e9 : ∀ r, r ∈ [Reg.r9, .r10, .r11, .r12, .r13, .r14] → t2.gpr r = s.gpr r := fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rw [g2 r (by rcases hr with h | h | h | h | h | h <;> subst h <;> decide),
        g1 r (by rcases hr with h | h | h | h | h | h <;> subst h <;> decide)]
    have hs9 : sel t2 true = sel s true := by
      simp only [sel, ↓reduceIte, e9 .r9 (by decide), e9 .r10 (by decide), e9 .r11 (by decide),
        e9 .r12 (by decide), e9 .r13 (by decide), e9 .r14 (by decide)]
    have hsp := W7h_split s
    have hdp := D7_split t2
    have l1 := lv_lt6 t2 false
    have l2 := lv_lt6 s true
    rw [d1] at d2
    generalize val6 (fun i => (Wb s.mem base C.mo i).toNat) = M at *
    cases c
    · simp only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at d2
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [hs9, Nat.mod_eq_of_lt (by simp only [Bool.toNat_true] at d2; omega)]
      simp only [Bool.toNat_true] at d2
      omega
  · have hl : C.out + 8 * (sel t2 c).length ≤ 2 ^ 64 := by
      simp only [sel, List.length_cons, List.length_nil]; omega
    rw [m3, m2, m1]
    exact (wrs_outside base _ _ _ hl).mono (by omega) (by simp only [sel, List.length_cons, List.length_nil]; omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hr
    rw [g3 r (by simp [h0, h1, h2, h3, h4, h5]), g2 r (by simp [R7, h0, h1, h2, h3, h4, h5, h6]),
      g1 r (by simp [h0, h1, h2, h3, h4, h5])]


/-- The reduction by `2^19` divides exactly: `q = m' W mod 2^19` with `m' m ≡ -1 (mod 2^52)`. -/
theorem div19 {W M w0 m0 minv : Nat} (hW : W % 2 ^ 64 = w0) (hM : M % 2 ^ 64 = m0)
    (hmi : minv * m0 % 2 ^ 52 = 2 ^ 52 - 1) : (W + minv * w0 % 2 ^ 19 * M) % 2 ^ 19 = 0 := by
  have eW := Nat.mod_add_div W (2 ^ 64)
  have eM := Nat.mod_add_div M (2 ^ 64)
  have eq := Nat.mod_add_div (minv * w0) (2 ^ 19)
  have ek := Nat.mod_add_div (minv * m0) (2 ^ 52)
  rw [hW] at eW
  rw [hM] at eM
  rw [hmi] at ek
  generalize W / 2 ^ 64 = A at eW
  generalize M / 2 ^ 64 = B at eM
  generalize minv * w0 / 2 ^ 19 = C at eq
  generalize minv * m0 / 2 ^ 52 = K at ek
  generalize minv * w0 % 2 ^ 19 = Q at eq ⊢
  have key : ((W + Q * M : Nat) : Int) = 2 ^ 19 * ((w0 : Int) * 2 ^ 33 * (K + 1) + 2 ^ 45 * A + Q * 2 ^ 45 * B -
      (C : Int) * m0) := by
    have eW' : (W : Int) = w0 + 2 ^ 64 * A := by exact_mod_cast eW.symm
    have eM' : (M : Int) = m0 + 2 ^ 64 * B := by exact_mod_cast eM.symm
    have eq' : (Q : Int) + 2 ^ 19 * C = (minv : Int) * w0 := by exact_mod_cast eq
    have ek' : ((2 ^ 52 - 1 : Nat) : Int) + 2 ^ 52 * K = (minv : Int) * m0 := by exact_mod_cast ek
    rw [show ((2 ^ 52 - 1 : Nat) : Int) = 2 ^ 52 - 1 by norm_num] at ek'
    push_cast
    linear_combination eW' + (Q : Int) * eM' + (m0 : Int) * eq' - (w0 : Int) * ek'
  omega

/-- The finish's value: `W = ±D + 32 m` (modulo `2^448`), its reduction `R = (W + q m) / 2^19` below `2 m`, and
`R mod m` is `±D / 2^19` modulo `m`, `0` when `m ∣ D`. -/
theorem fin_int {M : Nat} {D : Int} (hM0 : 0 < M) (hMo : M % 2 = 1) (hM : M < (2 ^ 64) ^ 6) (hD : |D| < 31 * M)
    (b : Prop) [Decidable b] {W : Nat} (hWl : W < (2 ^ 64) ^ 7)
    (hW : (W : Int) % (2 ^ 64) ^ 7 = ((if b then -D else D) + 32 * M) % (2 ^ 64) ^ 7) {q : Nat} (hq : q < 2 ^ 19)
    (hdiv : (W + q * M) % 2 ^ 19 = 0) :
    (W + q * M) / 2 ^ 19 < 2 * M ∧
      (M : Int) ∣ (((W + q * M) / 2 ^ 19 % M : Nat) : Int) * 2 ^ 19 - (if b then -D else D) ∧
      ((M : Int) ∣ D → (W + q * M) / 2 ^ 19 % M = 0) := by
  generalize hS : (if b then -D else D) = S at hW ⊢
  have hSD : |S| = |D| := by rw [← hS]; split <;> simp
  have hS1 := (abs_lt.mp (hSD ▸ hD : |S| < 31 * (M : Int)))
  have hF : (W : Int) = S + 32 * M := by
    rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hWl), Int.emod_eq_of_lt (by omega) (by
      have : (M : Int) < (2 ^ 64) ^ 6 := by exact_mod_cast hM
      have : (0 : Int) < (2 ^ 64) ^ 6 := by positivity
      nlinarith)] at hW
    exact hW
  have hR := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdiv)
  generalize (W + q * M) / 2 ^ 19 = R at hR ⊢
  have hqM : q * M ≤ (2 ^ 19 - 1) * M := Nat.mul_le_mul_right _ (by omega)
  have hRi : (R : Int) * 2 ^ 19 = S + 32 * M + q * M := by
    rw [← hF]; exact_mod_cast hR
  refine ⟨?_, ?_, fun hd => ?_⟩
  · have : W < 63 * M := by omega
    omega
  · have e := Nat.mod_add_div R M
    have e' : ((R % M : Nat) : Int) = R - M * (R / M : Nat) := by
      have : ((R % M : Nat) : Int) + M * (R / M : Nat) = R := by exact_mod_cast e
      linarith
    rw [e']
    exact ⟨32 + q - (R / M : Nat) * 2 ^ 19, by linear_combination hRi⟩
  · have hdS : (M : Int) ∣ S := by
      rw [← hS]; split
      · exact (Int.dvd_neg).mpr hd
      · exact hd
    have h2 : (M : Int) ∣ 2 ^ 19 * R := by
      rw [mul_comm, hRi]
      exact Int.dvd_add (Int.dvd_add hdS (Dvd.intro_left _ rfl)) (Dvd.intro_left _ rfl)
    have h3 := VG.Proof.Divstep52.odd_dvd_of_dvd_pow_mul (by exact_mod_cast hMo) 19 h2
    exact Nat.mod_eq_zero_of_dvd (by exact_mod_cast h3)


/-! ## The words' end, whole -/

/-- The registers the words' end writes. -/
def tailRegs : List Reg := [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

/-- From `d`'s seven words in `r8`–`r14` (`W7 ≡ D` modulo `2^448`) and `f`'s low limb at `src`:
`d` negated if `f = -1`, `32 m` added, one reduction by `2^19` and the conditional subtraction leave
at `out` a number below `m` that is `±D / 2^19` modulo `m` (`0` when `m ∣ D`), writing no memory but `out`. -/
theorem wtail_ok (C : Cfg) {src : MemOp} {s : State} {base : Addr} {Z : Nat} (hs : WSB C s base Z)
    {F0 : BitVec 64} (hf : s.load64 (s.ea src) = some F0) {D : Int} (hW : (W7 s : Int) % (2 ^ 64) ^ 7 = D % (2 ^ 64) ^ 7)
    {M : Nat} (hMv : val6 (fun i => (Wb s.mem base C.mo i).toNat) = M) (hDb : |D| < 31 * M) (hM0 : 0 < M)
    (hMo : M % 2 = 1) (hM : M < (2 ^ 64) ^ 6)
    (hmi : (wsw s.mem base C.minv).toNat * (wsw s.mem base C.mo).toNat % 2 ^ 52 = 2 ^ 52 - 1)
    (hmo : C.mo + 48 ≤ Z) (hmi8 : C.minv + 8 ≤ Z) (hout : C.out + 48 ≤ Z) :
    WP isa (.block (ngcAt src ++ (a32 C ++ (rdc C ++ csc C)))) s fun t =>
      VG.Proof.Mont.wordsVal t.mem base C.out 6 < M ∧
      (M : Int) ∣ (VG.Proof.Mont.wordsVal t.mem base C.out 6 : Int) * 2 ^ 19 - (if F0.toNat / 2 % 2 = 1 then -D else D) ∧
      ((M : Int) ∣ D → VG.Proof.Mont.wordsVal t.mem base C.out 6 = 0) ∧
      VG.Proof.Mont.Outside base C.out 48 s.mem t.mem ∧ GKeep tailRegs s t ∧ restM t = restM s := by
  have hW' : Int.ModEq ((2 ^ 64) ^ 7) (W7 s) D := hW
  rw [WP.block_append_iff]
  refine (ngcAt_ok hf).mono fun t3 ⟨v3, g3, r3, m3⟩ => ?_
  have hs3 := hs.of (g3 .rdi (by decide)) (restM_wr r3)
  rw [WP.block_append_iff]
  refine (a32_ok C hs3 hmo).mono fun t4 ⟨v4, g4, r4, m4⟩ => ?_
  have hs4 := hs3.of (g4 .rdi (by decide)) (restM_wr r4)
  rw [WP.block_append_iff]
  refine (rdc_ok C hs4 hmo hmi8).mono fun t5 ⟨v5, g5, r5, m5⟩ => ?_
  have hs5 := hs4.of (g5 .rdi (by decide)) (restM_wr r5)
  have e4 : t4.mem = s.mem := by rw [m4, m3]
  rw [e4, hMv] at v5
  rw [m3, hMv] at v4
  have hW3 : Int.ModEq ((2 ^ 64) ^ 7) (W7 t3) (if F0.toNat / 2 % 2 = 1 then -D else D) := by
    split_ifs with hc
    · simp only [hc, ↓reduceIte] at v3; exact (v3 : Int.ModEq _ _ _).trans hW'.neg
    · simp only [hc, ↓reduceIte] at v3; exact (v3 : Int.ModEq _ _ _).trans hW'
  have hW4 : Int.ModEq ((2 ^ 64) ^ 7) (W7 t4) ((if F0.toNat / 2 % 2 = 1 then -D else D) + 32 * M) :=
    (v4 : Int.ModEq _ _ _).trans (hW3.add_right _)
  have hr8 : W7 t4 % 2 ^ 64 = (t4.gpr .r8).toNat := by
    have := (t4.gpr .r8).isLt
    simp only [W7, val7, w, W8, List.getD_cons_zero, List.getD_cons_succ]
    omega
  have hm0 : M % 2 ^ 64 = (wsw s.mem base C.mo).toNat := by
    rw [← hMv]
    have := (wsw s.mem base C.mo).isLt
    simp only [val6, Wb, Nat.mul_zero, Nat.add_zero]
    omega
  have hdiv := div19 hr8 hm0 hmi
  obtain ⟨hR, hRv, hR0⟩ := fin_int hM0 hMo hM hDb (F0.toNat / 2 % 2 = 1) (W7_lt t4) hW4
    (q := (wsw s.mem base C.minv).toNat * (t4.gpr .r8).toNat % 2 ^ 19) (Nat.mod_lt _ (by decide)) hdiv
  rw [← v5] at hR hRv hR0
  have e5 : t5.mem = s.mem := by rw [m5, e4]
  refine (csc_ok C hs5 hmo hout (by rw [e5, hMv]; exact hR)).mono fun t ⟨v6, o6, g6, r6⟩ => ?_
  rw [e5, hMv] at v6
  refine ⟨by rw [v6]; exact Nat.mod_lt _ hM0, by rw [v6]; exact hRv, fun hd => by rw [v6]; exact hR0 hd, e5 ▸ o6,
    fun x hx => ?_, r6.trans (r5.trans (r4.trans r3))⟩
  simp only [tailRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hx
  rw [g6 x (by simp [h0, h1, h2, h3, h4, h5, h12]), g5 x (by simp [h0, h2, h3, h5, h6, h7, h8, h9, h10, h11, h12]),
    g4 x (by simp [A32R, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]),
    g3 x (by simp [h2, h3, h5, h6, h7, h8, h9, h10, h11])]

theorem val6_wordsVal (m : Mem) (base : Addr) (o : Nat) :
    val6 (fun i => (Wb m base o i).toNat) = VG.Proof.Mont.wordsVal m base o 6 := by
  simp only [val6, Wb, wsw, VG.Proof.Mont.wordsVal, Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.add_assoc,
    Nat.reduceMul, Nat.reduceAdd]

end VG.Proof.Weierstrass.X86_64.Inv30
