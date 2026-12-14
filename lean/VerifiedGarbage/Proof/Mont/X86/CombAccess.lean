module

public import VerifiedGarbage.Impl.Mont.X86.CombTable
public import VerifiedGarbage.Proof.Mont.Words32
public import VerifiedGarbage.Proof.Mont.X86.Words
public import VerifiedGarbage.Proof.Mont.X86.Rt.Base
import VerifiedGarbage.Proof.Bignum.X86.PublicRt.Loops
import VerifiedGarbage.Proof.Mont.X86.WordOps
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.Mont.X86.ContextFrame
public import VerifiedGarbage.Proof.Dsa.X86.PowCorrect
import VerifiedGarbage.Proof.Dsa.Arithmetic
import VerifiedGarbage.Proof.Bignum.Math
import VerifiedGarbage.Proof.Mont.X86.PowerInit
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Mont.X86.ContextLayout
import VerifiedGarbage.Proof.Mont.X86.DynamicFrame
import VerifiedGarbage.Proof.Mont.X86.ContextMul
import VerifiedGarbage.Proof.Mont.X86.ContextMath
import VerifiedGarbage.Proof.Mont.X86.ExponentInitMath
import VerifiedGarbage.Proof.Mont.X86.WindowSelect
public import VerifiedGarbage.Impl.Mont.X86.Window

/-! ### `Mont.X86.CombFrame`, which the modules that import this one used -/

section

/-! ### Products by a call

Every product of the comb is a call of `vg_rsa_mont_mul_at` (`Pow.mul`), which
writes its slot, the callee's range at slot 1 and the 96 bytes of stack
below `esp` (`OutsS`). -/

section

@[expose] public section
namespace VG.Proof.Dsa.X86.Pow.OutsS
open VG VG.X86 VG.Proof.Mont

variable {base : Addr} {sp : BitVec 32} {rs rs' : List (Nat × Nat)} {m m' : Mem}

theorem refl (base : Addr) (sp : BitVec 32) (rs : List (Nat × Nat)) (m : Mem) : OutsS base sp rs m m :=
  fun _ _ _ => rfl

theorem mono (h : OutsS base sp rs m m') (hr : ∀ r ∈ rs, r ∈ rs' := by decide) : OutsS base sp rs' m m' :=
  fun x hx hz => h x (fun r h' => hx r (hr r h')) hz

theorem of_outside {o len : Nat} (h : Outside base o len m m') (hr : (o, len) ∈ rs) : OutsS base sp rs m m' :=
  of_outs (Outs.of_outside h hr)

/-- Changes within some ranges, as changes within ranges covering them. -/
theorem cover (h : OutsS base sp rs m m') (hc : ∀ r ∈ rs, ∃ q ∈ rs', q.1 ≤ r.1 ∧ r.1 + r.2 ≤ q.1 + q.2) :
    OutsS base sp rs' m m' :=
  h.widen fun y hy r hr => by
    obtain ⟨q, hq, lo, hi⟩ := hc r hr
    have := hy q hq
    omega_using [lo, hi, this]

end VG.Proof.Dsa.X86.Pow.OutsS

@[expose] public section
namespace VG.Proof.Mont.X86.Comb
open VG VG.X86 VG.X86.Wp VG.Impl.Mont VG.Impl.Mont.X86 VG.Impl.Mont.X86.Dynamic VG.Proof.Mont VG.Proof.Mont.X86
open VG.Proof.Mont.X86.Dynamic
open VG.Proof.Dsa.X86.Pow (OutsS slot_lin)

/-- What a product into slot `o` changes in the working space. -/
def mulRanges (n o : Nat) : List (Nat × Nat) := [(slot n o, 8*n), (slot n 1, 24*n+56)]

/-- A product of slots of the context, by a call. -/
theorem mul_ok {n m size o a b : Nat} {base : Addr} {s : State}
    (C : Context n m base size s) (R : CallRoom (s.gpr .esp) base size) (hn : 5 ≤ n)
    (ho : 4 ≤ o) (ho7 : o ≤ 7) (ha : 4 ≤ a) (ha7 : a ≤ 7) (hb : 4 ≤ b) (hb7 : b ≤ 7)
    (hB : wordsVal s.mem base (slot n b) n < m) :
    WP isa (VG.Impl.Dsa.X86.Pow.mul n o a b) s fun t =>
      Context n m base size t ∧ Keeps [.eax, .ecx, .edx] s t ∧
      OutsS base (s.gpr .esp) (mulRanges n o) s.mem t.mem ∧
      wordsVal t.mem base (slot n o) n < m ∧
      wordsVal t.mem base (slot n o) n * 2^(64*n) % m =
        wordsVal s.mem base (slot n a) n * wordsVal s.mem base (slot n b) n % m := by
  refine WP.mono (VG.Proof.Dsa.X86.Pow.mul_ok C R (by omega_using [hn]) ho ho7 ha ha7 hb hb7 hB)
    fun t ⟨cs, rd, wr, O, L, V⟩ => ?_
  have K : Keeps [.eax, .ecx, .edx] s t :=
    ⟨fun r hr => cs r (by revert hr; cases r <;> simp [calleeSaved]), rd, wr⟩
  have lo := Nat.mul_le_mul_right (16 * n + 8) ho
  have hi := Nat.mul_le_mul_right (16 * n + 8) ho7
  refine ⟨VG.Proof.Dsa.X86.Pow.Context.outsS_keep C R K (by decide) (by decide) O
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp only [VG.Impl.Dsa.X86.Pow.calleeScratch, slot_lin] <;> omega_arith)
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp only [VG.Impl.Dsa.X86.Pow.calleeScratch, slot_lin] <;> omega_using []),
    K, O, L, V⟩

/-- A number from slot 3 on, apart from slot `o`, keeps its value across a product into slot `o`. -/
theorem mul_keep {n size o d k : Nat} {base : Addr} {sp : BitVec 32} {m₁ m₂ : Mem}
    (O : OutsS base sp (mulRanges n o) m₁ m₂) (R : CallRoom sp base size) (nw : base.toNat + size ≤ 2 ^ 32)
    (hn : 5 ≤ n) (h3 : slot n 3 ≤ d) (ho : d + 4*k ≤ slot n o ∨ slot n o + 8*n ≤ d) (hs : d + 4*k ≤ size) :
    val32 m₂ base d k = val32 m₁ base d k := by
  refine O.val32 R nw (fun r hr => ?_) hs
  simp only [mulRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ho
  · simp only [slot_lin] at h3 ⊢; omega_using [hn, h3]

theorem mul_keepW {n size o d k : Nat} {base : Addr} {sp : BitVec 32} {m₁ m₂ : Mem}
    (O : OutsS base sp (mulRanges n o) m₁ m₂) (R : CallRoom sp base size) (nw : base.toNat + size ≤ 2 ^ 32)
    (hn : 5 ≤ n) (h3 : slot n 3 ≤ d) (ho : d + 8*k ≤ slot n o ∨ slot n o + 8*n ≤ d) (hs : d + 8*k ≤ size) :
    wordsVal m₂ base d k = wordsVal m₁ base d k := by
  rw [wordsVal_eq_val32, wordsVal_eq_val32]
  exact mul_keep O R nw hn h3 (by omega_using [ho]) (by omega_using [hs])

/-- Slot `i`, from 3 on and not `o`, keeps its value. -/
theorem mul_slot {n size o i : Nat} {base : Addr} {sp : BitVec 32} {m₁ m₂ : Mem}
    (O : OutsS base sp (mulRanges n o) m₁ m₂) (R : CallRoom sp base size) (nw : base.toNat + size ≤ 2 ^ 32)
    (cb : contextBytes n ≤ size) (hn : 5 ≤ n) (hi3 : 3 ≤ i) (hi : i < 9) (hio : i ≠ o) :
    wordsVal m₂ base (slot n i) n = wordsVal m₁ base (slot n i) n := by
  have sep := slot_sep (n := n) hio
  have b := slot_bound (n := n) hi
  have l3 := slot_le (n := n) (i := 2) (j := i) (by omega_using [hi3])
  simp only [stride] at sep b l3
  exact mul_keepW O R nw hn (by simp only [slot_lin] at l3 ⊢; omega_using [l3]) (by omega_using [sep])
    (by omega_using [cb, b])

/-- What the encoding changes. -/
def encodeRanges (n : Nat) : List (Nat × Nat) :=
  [(slot n 5, 8*n), (slot n 6, 8*n), (slot n 7, 8*n), (slot n 1, 24*n+56)]

/-- One in slot 7, `R mod m` in slot 6 and the base encoded in slot 5, each
product by a call. -/
theorem encode_ok {n size m : Nat} {base : Addr} {s : State}
    (C : Context n m base size s) (R : CallRoom (s.gpr .esp) base size) (hn : 5 ≤ n)
    (r2 : wordsVal s.mem base (slot n 4) n = 2^(128*n) % m) :
    WP isa (VG.Impl.Mont.X86.Comb.encode (VG.Impl.Dsa.X86.Pow.mul n) n) s fun t =>
      Context n m base size t ∧
      wordsVal t.mem base (slot n 6) n = 2^(64*n) % m ∧
      wordsVal t.mem base (slot n 5) n = wordsVal s.mem base (slot n 5) n * 2^(64*n) % m ∧
      OutsS base (s.gpr .esp) (encodeRanges n) s.mem t.mem ∧ Keeps powerClob s t := by
  have nw := C.scr.nowrap
  have cb := C.size_le
  have b7 := slot_bound (n := n) (i := 7) (by decide)
  have s07 := slot_le (n := n) (i := 0) (j := 7) (by decide)
  simp only [stride] at b7 s07
  unfold VG.Impl.Mont.X86.Comb.encode
  refine WP.seq (WP.mono (one_ok C.scr (by omega_using [hn]) (by omega_using [cb, b7])) fun u ⟨O₁, V₁, K₁⟩ => ?_)
  have C₁ := C.outside_keep K₁ (by decide) (by decide) O₁ (.inl (by omega_using [s07]))
    (by have := slot_header n 7; omega_using [s07])
  have e₁ : u.gpr .esp = s.gpr .esp := K₁.1 _ (by decide)
  have keep₁ : ∀ {i : Nat}, i < 9 → i ≠ 7 → wordsVal u.mem base (slot n i) n = wordsVal s.mem base (slot n i) n := by
    intro i hi hi7
    have sep := slot_sep (n := n) hi7
    have b := slot_bound (n := n) hi
    simp only [stride] at sep b
    exact O₁.wordsVal (by omega_using [sep]) (by omega_using [cb, nw, b])
  have x₁ : wordsVal u.mem base (slot n 4) n = 2^(128*n) % m := (keep₁ (by decide) (by decide)).trans r2
  refine WP.seq (WP.mono (mul_ok C₁ (e₁ ▸ R) hn (o := 6) (a := 4) (b := 7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by rw [V₁]; exact C.gt_one)) fun v ⟨C₂, K₂, O₂, L₂, P₂⟩ => ?_)
  have e₂ : v.gpr .esp = s.gpr .esp := (K₂.1 _ (by decide)).trans e₁
  have RR : 2 ^ (128 * n) = 2 ^ (64 * n) * 2 ^ (64 * n) := by rw [← Nat.pow_add]; congr 1; omega_arith
  have y₂ : wordsVal v.mem base (slot n 6) n = 2 ^ (64 * n) % m := by
    obtain w := VG.Proof.Dsa.mont_decode C.coprime (A := wordsVal u.mem base (slot n 4) n) (a := 2 ^ (64 * n))
      (by rw [x₁, Nat.mod_mod, RR]) (by rw [P₂, V₁])
    rwa [Nat.mod_eq_of_lt L₂] at w
  rw [e₁] at O₂
  have x₂ : wordsVal v.mem base (slot n 4) n = 2^(128*n) % m :=
    (mul_slot O₂ R nw cb hn (by decide) (by decide) (by decide)).trans x₁
  have g₂ : wordsVal v.mem base (slot n 5) n = wordsVal s.mem base (slot n 5) n :=
    (mul_slot O₂ R nw cb hn (by decide) (by decide) (by decide)).trans (keep₁ (by decide) (by decide))
  refine WP.mono (mul_ok C₂ (e₂ ▸ R) hn (o := 5) (a := 5) (b := 4) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by rw [x₂]; exact Nat.mod_lt _ (by have := C.gt_one; omega_using [this])))
    fun t ⟨C₃, K₃, O₃, L₃, P₃⟩ => ?_
  rw [e₂] at O₃
  refine ⟨C₃, (mul_slot O₃ R nw cb hn (by decide) (by decide) (by decide)).trans y₂, ?_, ?_,
    (K₁.mono (by decide)).trans ((K₂.mono (by decide)).trans (K₃.mono (by decide)))⟩
  · obtain w := VG.Proof.Bignum.mont_cancel C.coprime (o := wordsVal t.mem base (slot n 5) n)
      (c := wordsVal s.mem base (slot n 5) n * 2 ^ (64 * n)) (by rw [P₃, x₂, g₂, Nat.mul_mod_mod, RR, Nat.mul_assoc])
    rwa [Nat.mod_eq_of_lt L₃] at w
  · exact ((OutsS.of_outside O₁ (by simp [encodeRanges])).trans (O₂.mono (by
      intro r hr; simp only [mulRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp [encodeRanges]))).trans (O₃.mono (by
      intro r hr; simp only [mulRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp [encodeRanges]))

end VG.Proof.Mont.X86.Comb

end

/-! Shared memory geometry for the retained comb and arithmetic scratch. -/

@[expose] public section
namespace VG.Proof.Mont.X86.Comb
open VG VG.X86 VG.Impl.Mont VG.Impl.Mont.X86 VG.Impl.Mont.X86.Dynamic
open VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Mont.X86.Dynamic
open VG.Proof.Dsa.X86.Pow (OutsS slot_lin)

structure Layout (n context size : Nat) : Prop where
  positive : 0 < n
  apart : contextBytes n ≤ context
  bound : context+272*n ≤ size

theorem Layout.slot {n context size : Nat} (L : Layout n context size) {i : Nat} (hi : i < 9) :
    slot n i+8*n ≤ context := by
  have := slot_bound (n := n) hi
  have := L.apart
  unfold stride at *
  omega_arith

theorem entry_apart (n tab : Nat) {j k : Nat} (h : j ≠ k) :
    entry n tab j+8*n ≤ entry n tab k ∨ entry n tab k+8*n ≤ entry n tab j := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · left
    have := Nat.mul_le_mul_left (8*n) (show j+1 ≤ k by omega_using [h])
    simp only [Nat.mul_add, Nat.mul_one] at this
    unfold entry; omega_using [this]
  · right
    have := Nat.mul_le_mul_left (8*n) (show k+1 ≤ j by omega_using [h])
    simp only [Nat.mul_add, Nat.mul_one] at this
    unfold entry; omega_using [this]

theorem Layout.entry {n context size : Nat} (_L : Layout n context size) {j : Nat} (hj : j < 32) :
    context+16*n ≤ entry n (context+16*n) j ∧
    entry n (context+16*n) j+8*n ≤ context+272*n := by
  have := Nat.mul_le_mul_left (8*n) (show j+1 ≤ 32 by omega_using [hj])
  simp only [Nat.mul_add, Nat.mul_one] at this
  unfold VG.Impl.Mont.X86.Dynamic.entry
  omega_using [this]

theorem outside_high_context {n context size m d len : Nat} {base : Addr} {s t : State}
    (L : Layout n context size) (C : Context n m base size s) {rs : List Reg}
    (K : Keeps rs s t) (hdi : .edi ∉ rs) (hsp : .esp ∉ rs)
    (O : Outside base d len s.mem t.mem) (hd : context ≤ d) : Context n m base size t := by
  apply C.outside_keep K hdi hsp O
  · left; have := L.slot (i := 0) (by decide); omega_using [hd, this]
  · have := slot_header n 9; have := L.apart; change slot n 9 ≤ context at this; omega_arith

/-- A retained-context write preserves every arithmetic slot. -/
theorem high_write_low {n context size i d len : Nat} {base : Addr} {s t : State}
    (L : Layout n context size) {dd : Nat} (hs : Scr s base size dd) (hi : i < 9)
    (O : Outside base d len s.mem t.mem) (hd : context ≤ d) :
    wordsVal t.mem base (slot n i) n = wordsVal s.mem base (slot n i) n := by
  have bound := L.slot hi
  have size := L.bound
  have nw := hs.nowrap
  exact O.wordsVal (.inl (by omega_using [hd, bound])) (by omega_using [bound, size, nw])

theorem encode_high {n context size d : Nat} {base : Addr} {sp : BitVec 32} {s t : Mem}
    (L : Layout n context size) (R : CallRoom sp base size) (nw : base.toNat + size ≤ 2 ^ 32)
    (O : OutsS base sp (encodeRanges n) s t) (hd : context ≤ d) (hz : d+8*n ≤ size) :
    wordsVal t base d n = wordsVal s base d n := by
  have apart := L.apart
  rw [wordsVal_eq_val32, wordsVal_eq_val32]
  refine O.val32 R nw (fun r hr => ?_) (by omega_using [hz])
  simp only [contextBytes, slot_lin] at apart
  simp only [encodeRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> right <;> simp only [slot_lin] <;> omega_using [apart, hd]

theorem high_copy_ok {n context size m src dst : Nat} {base : Addr} {s : State}
    (L : Layout n context size) (C : Context n m base size s)
    (hb : src+8*n ≤ size) (hd : context ≤ dst) (hz : dst+8*n ≤ size)
    (sep : dst=src ∨ dst+8*n ≤ src ∨ src+8*n ≤ dst) :
    WP isa (copyWords n src dst) s fun t => Context n m base size t ∧
      wordsVal t.mem base dst n = wordsVal s.mem base src n ∧
      Outside base dst (8*n) s.mem t.mem ∧ Keeps [.eax, .ecx, .edx, .ebp] s t := by
  refine WP.mono (copyWords_ok C.scr L.positive hb hz sep) fun t ⟨V, O, K⟩ =>
    ⟨outside_high_context L C K (by decide) (by decide) O hd, V, O, K⟩

/-- Enlarge disjoint write ranges without changing their meaning. -/
theorem widen {base : Addr} {rs qs : List (Nat × Nat)} {s t : Mem}
    (O : Outs base rs s t)
    (h : ∀ r ∈ rs, ∃ q ∈ qs, q.1 ≤ r.1 ∧ r.1+r.2 ≤ q.1+q.2) : Outs base qs s t := by
  intro x hx
  apply O x
  intro r hr
  obtain ⟨q, hq, lo, hi⟩ := h r hr
  have := hx q hq
  omega_using [lo, hi, this]

end VG.Proof.Mont.X86.Comb

end

end

/-! ### `Mont.X86.CombCopy`, which only this module used -/

section

/-! A shared public-pointer copy loop for comb construction and selection. -/

@[expose] public section
namespace VG.Proof.Mont.X86.Comb
open VG VG.X86 VG.X86.Wp VG.Impl.Mont.X86 VG.Proof.Mont VG.Proof.Mont.X86
open VG.Proof.Mont.X86.Rt
open VG.Proof.Bignum.X86.PublicRt (countLoop ptr4)

private theorem count_one {x : BitVec 32} {N i : Nat} (h : x.toNat = N-i) (hi : i < N) :
    (x-1#32).toNat = N-(i+1) ∧ (x-1#32 == 0) = decide (i+1 = N) := by
  have value : (x-1#32).toNat = N-(i+1) := by
    rw [BitVec.toNat_sub, h]
    change (2^32 - 1 + (N-i)) % 2^32 = _
    have := x.isLt
    omega_using [h, hi]
  refine ⟨value, ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro hz; have := congrArg BitVec.toNat hz; rw [value] at this; change N-(i+1) = 0 at this; omega_using [hi, this]
  · intro hiN; apply BitVec.eq_of_toNat_eq; rw [value]; change N-(i+1) = 0; omega_using [hiN]

/-- Both copy directions use the same proof. Only public pointers advance;
source and destination must be separate. -/
theorem copyLoop_ok {s : State} {W : Addr} {size x y sd dd N : Nat} {src dst : Reg}
    (hw : Ws s W size) (hN : 0 < N)
    (hs : src ∈ [.ecx, .ebp]) (hd : dst ∈ [.ecx, .ebp])
    (hx : x+sd+4*N ≤ size) (hy : y+dd+4*N ≤ size)
    (sep : x+sd+4*N ≤ y+dd ∨ y+dd+4*N ≤ x+sd)
    (ps : PtrAt s W src x) (pd : PtrAt s W dst y)
    (count : (s.gpr .ebx).toNat = N) :
    WP isa (VG.Impl.Mont.X86.Comb.copyLoop (at_ src sd) (at_ dst dd)) s fun t =>
      Outside W (y+dd) (4*N) s.mem t.mem ∧
      val32 t.mem W (y+dd) N = val32 s.mem W (x+sd) N ∧
      Keeps [.eax, .ebx, .ecx, .ebp] s t := by
  have nw := hw.nowrap
  unfold VG.Impl.Mont.X86.Comb.copyLoop
  refine WP.mono (countLoop hN (fun i t =>
      Keeps [.eax, .ebx, .ecx, .ebp] s t ∧ PtrAt t W src (x+4*i) ∧ PtrAt t W dst (y+4*i) ∧
      (t.gpr .ebx).toNat = N-i ∧ Outside W (y+dd) (4*i) s.mem t.mem ∧
      val32 t.mem W (y+dd) i = val32 s.mem W (x+sd) i) ?_
    ⟨Keeps.refl _ _, by simpa using ps, by simpa using pd, by simpa using count,
      Outside.refl _ _ _ _, rfl⟩) fun t ⟨K, _, _, _, O, V⟩ => ⟨O, V, K⟩
  rintro i t hi ⟨K, PS, PD, C, O, V⟩
  have ht := hw.of_keeps K
  have dst_eax : dst ≠ .eax := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide
  refine wp_movS (readSrc_ptr ht PS (d := sd) (by omega_arith)) fun u U _ => ?_
  have hu := ht.of_keeps U.keeps
  have PD' : PtrAt u W dst (y+4*i) := by rw [PtrAt, U.other dst dst_eax]; exact PD
  refine wp_storeS (ea_ptr hu PD' (d := dd) (by omega_arith))
    (ws_write hu (y := y+4*i+dd) (n := 4) (by omega_arith)) fun v M => ?_
  refine wp_addS rfl fun v₁ A _ => wp_addS rfl fun v₂ B _ => wp_subZ rfl fun v₃ D Z => WP.block_nil ?_
  have C' : v₂.gpr .ebx = t.gpr .ebx := by
    rw [B.other _ (by decide), A.other _ (by decide), M.gpr, U.other _ (by decide)]
  obtain ⟨newCount, zero⟩ := count_one C hi
  have pointers : ∀ r ∈ [.ecx, .ebp], v₃.gpr r = t.gpr r + 4 := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [D.other _ (by decide), B.other _ (by decide), A.gpr, M.gpr, U.other _ (by decide)]; rfl
    · rw [D.other _ (by decide), B.gpr, A.other _ (by decide), M.gpr, U.other _ (by decide)]; rfl
  have mem : v₃.mem = u.mem.writeW (off W (y+4*i+dd)) (u.gpr .eax) := by
    rw [D.mem, B.mem, A.mem, M.mem]
  refine ⟨⟨((((K.widen U.keeps).trans (M.keeps _)).widen A.keeps).widen B.keeps).widen D.keeps,
    ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [PtrAt, pointers src hs]; exact ptr4 PS
  · rw [PtrAt, pointers dst hd]; exact ptr4 PD
  · rw [D.gpr, C']; exact newCount
  · rw [mem, U.mem]
    exact (O.mono (Nat.le_refl _) (by omega_arith)).trans
      ((writeW32_outside _ _ _ (by omega_arith)).mono (by omega_arith) (by omega_arith))
  · rw [mem, show y+4*i+dd = y+dd+4*i by omega_arith, val32_store nw (by omega_arith), U.mem, V, U.gpr]
    rw [val32_succ]
    congr 1
    congr 1
    change w32 t.mem W (x+4*i+sd) = w32 s.mem W (x+sd+4*i)
    rw [show x+4*i+sd = x+sd+4*i by omega_arith]
    exact O.w32 (by omega_arith) (by omega_arith)
  · rw [Z, C', zero]

/-- The same public pointer setup serves both table reads and table writes. -/
theorem copySetup_ok {s : State} {W : Addr} {size n tab : Nat} {index : Src} {v : BitVec 32}
    {dd : Nat} (hs : Scr s W size dd) (hn : 8*n < 2^32) (hv : readSrc s index = some v) :
    WP isa (VG.Impl.Mont.X86.Comb.copySetup n tab index) s fun t =>
      t.mem = s.mem ∧ PtrAt t W .ecx (tab+8*n*v.toNat) ∧ PtrAt t W .ebp 0 ∧
      (t.gpr .ebx).toNat = 2*n ∧ Keeps [.eax, .ebx, .ecx, .edx, .ebp] s t := by
  unfold VG.Impl.Mont.X86.Comb.copySetup
  refine wp_movS hv fun s₁ U₁ _ => wp_movS rfl fun s₂ U₂ _ => wp_mul fun s₃ U₃ => ?_
  refine wp_addS rfl fun s₄ U₄ _ => wp_addS rfl fun s₅ U₅ _ => wp_movS rfl fun s₆ U₆ _ => ?_
  refine wp_movS rfl fun s₇ U₇ _ => wp_movS rfl fun t U₈ _ => WP.block_nil ?_
  have E : s₂.gpr .eax = v := by rw [U₂.other _ (by decide), U₁.gpr]
  have D : s₂.gpr .edx = BitVec.ofNat 32 (8*n) := U₂.gpr
  have base : s₃.gpr .edi = s.gpr .edi := by
    rw [U₃.other _ (by decide) (by decide), U₂.other _ (by decide), U₁.other _ (by decide)]
  have K : Keeps [.eax, .ebx, .ecx, .edx, .ebp] s t :=
    (((((((U₁.keeps.mono (by decide)).widen U₂.keeps).widen U₃.keeps).widen U₄.keeps).widen
      U₅.keeps).widen U₆.keeps).widen U₇.keeps).widen U₈.keeps
  refine ⟨?_, ?_, ?_, ?_, K⟩
  · rw [U₈.mem, U₇.mem, U₆.mem, U₅.mem, U₄.mem, U₃.mem, U₂.mem, U₁.mem]
  · unfold PtrAt
    rw [U₈.other _ (by decide), U₇.other _ (by decide), U₆.gpr, U₅.gpr, U₄.gpr, U₃.eax, E, D, base]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hn, hs.edi_toNat]
    rw [Nat.mul_comm v.toNat]
    omega_using []
  · unfold PtrAt
    rw [U₈.other _ (by decide), U₇.gpr, U₆.other _ (by decide), U₅.other _ (by decide),
      U₄.other _ (by decide), base, hs.edi_toNat, Nat.add_zero]
    exact (Nat.mod_eq_of_lt (by rw [← hs.edi_toNat]; exact (s.gpr .edi).isLt)).symm
  · rw [U₈.gpr]
    change (2*n) % 2^32 = 2*n
    exact Nat.mod_eq_of_lt (by omega_using [hn])

end VG.Proof.Mont.X86.Comb

end

end


/-! Public comb table access shares its pointer setup and copying proof. -/

@[expose] public section
namespace VG.Proof.Mont.X86.Comb
open VG VG.X86 VG.Impl.Mont.X86 VG.Impl.Mont.X86.Dynamic
open VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Mont.X86.Rt

theorem publicSelect_ok {s : State} {base : Addr} {size n tab dst : Nat}
    {dd : Nat} (hs : Scr s base size dd) (hn : 0 < n) (header : 8 ≤ size)
    (src : entry n tab (w32 s.mem base 4)+8*n ≤ size) (out : dst+8*n ≤ size)
    (sep : dst+8*n ≤ entry n tab (w32 s.mem base 4) ∨
      entry n tab (w32 s.mem base 4)+8*n ≤ dst) :
    WP isa (VG.Impl.Mont.X86.Comb.publicSelect n tab dst) s fun t =>
      Outside base dst (8*n) s.mem t.mem ∧
      wordsVal t.mem base dst n = wordsVal s.mem base (entry n tab (w32 s.mem base 4)) n ∧
      Keeps [.eax, .ebx, .ecx, .edx, .ebp] s t := by
  unfold VG.Impl.Mont.X86.Comb.publicSelect
  refine WP.seq (WP.mono (copySetup_ok hs (by have := hs.size_lt; omega_using [src, this])
    (readSrc_sc hs (d := 4) header)) fun u ⟨M, P, Q, C, K⟩ => ?_)
  have hu := hs.of_keeps K (by decide)
  refine WP.mono (copyLoop_ok (x := entry n tab (w32 s.mem base 4)) (y := 0) (sd := 0) (dd := dst)
    (N := 2*n) ⟨hu.wr, hu.nowrap⟩ (by omega_using [hn]) (by simp) (by simp)
    (by omega_using [src]) (by omega_using [out]) (by omega_using [sep]) P Q C) fun t ⟨O, V, K'⟩ => ?_
  refine ⟨?_, ?_, K.trans (K'.mono (by decide))⟩
  · simpa only [Nat.zero_add, show 4*(2*n) = 8*n by omega_using [], M] using O
  · simpa only [wordsVal_eq_val32, Nat.zero_add, Nat.add_zero, M] using V

theorem copyToComb_ok {s : State} {base : Addr} {size n tab src : Nat}
    {dd : Nat} (hs : Scr s base size dd) (hn : 0 < n)
    (input : src+8*n ≤ size) (out : entry n tab (s.gpr .esi).toNat+8*n ≤ size)
    (sep : src+8*n ≤ entry n tab (s.gpr .esi).toNat ∨
      entry n tab (s.gpr .esi).toNat+8*n ≤ src) :
    WP isa (VG.Impl.Mont.X86.Comb.copyToComb n tab src) s fun t =>
      Outside base (entry n tab (s.gpr .esi).toNat) (8*n) s.mem t.mem ∧
      wordsVal t.mem base (entry n tab (s.gpr .esi).toNat) n = wordsVal s.mem base src n ∧
      Keeps [.eax, .ebx, .ecx, .edx, .ebp] s t := by
  unfold VG.Impl.Mont.X86.Comb.copyToComb
  refine WP.seq (WP.mono (copySetup_ok hs (by have := hs.size_lt; omega_using [input, this]) rfl)
    fun u ⟨M, P, Q, C, K⟩ => ?_)
  have hu := hs.of_keeps K (by decide)
  refine WP.mono (copyLoop_ok (x := 0) (y := entry n tab (s.gpr .esi).toNat) (sd := src) (dd := 0)
    (N := 2*n) ⟨hu.wr, hu.nowrap⟩ (by omega_using [hn]) (by simp) (by simp)
    (by omega_using [input]) (by omega_using [out]) (by omega_using [sep]) Q P C) fun t ⟨O, V, K'⟩ => ?_
  refine ⟨?_, ?_, K.trans (K'.mono (by decide))⟩
  · simpa only [Nat.add_zero, show 4*(2*n) = 8*n by omega_using [], M] using O
  · simpa only [wordsVal_eq_val32, Nat.zero_add, Nat.add_zero, M] using V

end VG.Proof.Mont.X86.Comb
