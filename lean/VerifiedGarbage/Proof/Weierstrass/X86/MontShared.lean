module

public import VerifiedGarbage.Proof.Weierstrass.X86.MontCall
import VerifiedGarbage.Proof.Mont.X86.Instr
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.X25519.X86.Arith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.X86.Call
import VerifiedGarbage.Proof.Framework.X86.CallWith
import VerifiedGarbage.Proof.Mont.X86.Chain
import VerifiedGarbage.Proof.Mont.X86.Csub

/-!
# Montgomery arithmetic on x86 (32-bit): one product for two moduli

`mulCoreFn k m` (`Impl/Weierstrass/X86/Mont.lean`) is `mulFnI k m`'s product
by columns with the modulus's words and `-m⁻¹ mod 2³²` read from the own
working space at `modAt k` (`ModIn`) rather than from immediates: each
column's terms have the values of `mulFnI`'s (`redTermsW_colv`), and the
digit is the same (`colDigitW_ok`). `mulFnW` stores them there
(`modStores_ok`) and calls `mulCoreFn`, whose arguments are a word further up
the stack (`mulFnW_ok`). `mulFn_ok` is either function's.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86.Mont

open VG VG.X86 VG.X86.Wp VG.Impl.Mont VG.Impl.Mont.X86 VG.Impl.Weierstrass.X86.Mont
open VG.Proof.Mont VG.Proof.Mont.X86

section

open VG.Impl.X25519.X86 (Term)
open VG.Proof.X25519.X86 (v wv wd acc colv tval treads num num_succ num_congr num_add sub Keep Ctx)

/-! ## The modulus in the working space -/

/-- The nonzero words of `m` and `-m⁻¹ mod 2³²` at `modAt k` of the working
space at `x`. -/
structure ModIn (mem : Mem) (x : BitVec 32) (k m : Nat) : Prop where
  w : ∀ j < 2 * k, mw m j ≠ 0 → wd mem x (modAt k + 4 * j) = mw m j
  inv : wd mem x (modAt k + 8 * k) = minv32 (mod k m)

theorem modAt_eq (k : Nat) : modAt k = own k + 24 * k + 20 := by
  simp only [modAt, saveAt, tmpAt]; omega_arith

theorem modAt_le {k : Nat} (hk : k ≤ 9) (hk0 : 0 < k) : modAt k + 8 * k + 4 ≤ 4096 := by
  have := own_le hk; rw [modAt_eq]; omega_arith

/-- `ModIn` survives a change of memory within `[x + o, x + o + n)`, below
`modAt k`. -/
theorem ModIn.frame {mem mem' : Mem} {x : BitVec 32} {k m o n : Nat} (h : ModIn mem x k m)
    (hf : Frame [sub x o n] mem mem') (hx : x.toNat + 4096 ≤ 2 ^ 32) (hk : k ≤ 9) (hk0 : 0 < k)
    (hon : o + n ≤ modAt k) : ModIn mem' x k m := by
  have hle := modAt_le hk hk0
  refine ⟨fun j hj hz => ?_, ?_⟩
  · rw [VG.Proof.X25519.X86.wd_frame1 hf hx (by omega_using [hon, hle]) (by omega_using [hj, hle])
      (by omega_using [hon])]
    exact h.w j hj hz
  · rw [VG.Proof.X25519.X86.wd_frame1 hf hx (by omega_using [hon, hle]) (by omega_using [hle])
      (by omega_using [hon])]
    exact h.inv

theorem redTermsW_colv {mem : Mem} {x : BitVec 32} {k m : Nat} (hM : ModIn mem x k m) (Q c : Nat) :
    colv mem x (redTermsW k m Q (2 * k) c) = colv mem x (redTerms Q m (2 * k) c) := by
  rw [redTermsW, redTerms, colv_filterMap, colv_filterMap]
  refine sumTo_congr fun i _ => ?_
  by_cases h : i < 2 * k ∧ c - i < 2 * k ∧ mw m (c - i) ≠ 0
  · rw [ite_eq_left h, ite_eq_left h]
    simp only [Option.map_some, Option.getD_some, tval, wv, hM.w (c - i) h.2.1 h.2.2]
  · rw [ite_eq_right h, ite_eq_right h]

theorem redTermsW_reads {k m Q N c : Nat} {t : Term} (ht : t ∈ redTermsW k m Q N c) {d : Nat}
    (hd : d ∈ treads t) :
    (∃ i, i < c ∧ i < N ∧ c - i < N ∧ d = Q + 4 * i) ∨ ∃ j, j < N ∧ d = modAt k + 4 * j := by
  simp only [redTermsW, List.mem_filterMap, List.mem_range] at ht
  obtain ⟨i, hi, h⟩ := ht
  split at h
  next hc =>
    cases h
    simp only [treads, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact .inl ⟨i, hi, hc.1, hc.2.1, rfl⟩
    · exact .inr ⟨c - i, hc.2.1, rfl⟩
  next => cases h

/-- The digit's store, its product by `m_0` read from the working space, and
the shift. -/
theorem colShiftW_ok {W : Nat} {cl : Bool} {x : BitVec 32} {s : State} (hc : Ctx W x s cl) {k m o : Nat}
    {q : BitVec 32} (hq : s.gpr .eax = q) (hk : k ≤ 9) (hk0 : 0 < k) (hMod : ModIn s.mem x k m)
    (hm0 : mw m 0 ≠ 0) (ho : o + 4 ≤ modAt k) (ha : acc s < 2 ^ 72)
    (hz : (acc s + q.toNat * (mw m 0).toNat) % 2 ^ 32 = 0) :
    WP isa (.block (.store (Impl.X25519.X86.sc o) .eax ::
        (Impl.X25519.X86.accMul (.mem (Impl.X25519.X86.sc (modAt k))) ++
        ([.mov .ebx (.reg .ecx), .mov .ecx (.reg .ebp), .mov .ebp (.imm 0)] : List Instr)))) s
      fun u => Keep s u ∧ Frame [sub x o 4] s.mem u.mem ∧
        2 ^ 32 * acc u = acc s + wv u.mem x o * (mw m 0).toNat := by
  have hle := modAt_le hk hk0
  have hfit := hc.fit4
  refine wp_stm hc.edi (hc.inW4 (by omega_using [ho, hle]) (by decide)) fun s₁ u₁ => ?_
  have k₁ : Keep s s₁ := ⟨by rw [u₁.gpr], by rw [u₁.gpr], by rw [u₁.gpr], u₁.rd, u₁.wr⟩
  have hm₀ : readSrc s₁ (.mem (Impl.X25519.X86.sc (modAt k))) = some (mw m 0) := by
    rw [VG.Proof.X25519.X86.readSrc_sc (k₁.ctx hc) (by omega_using [hle]), u₁.mem,
      VG.Proof.X25519.X86.wd_write_ne _ _ (by omega_using [hle, hfit]) (by omega_using [ho, hle, hfit])
        (by omega_using [ho])]
    have := hMod.w 0 (by omega_using [hk0]) hm0
    rw [Nat.mul_zero, Nat.add_zero] at this
    rw [this]
  refine WP.block_append (WP.mono (VG.Proof.X25519.X86.accMul_ok (s := s₁) hm₀)
    fun s₂ ⟨a₂, k₂, m₂⟩ => ?_)
  refine wp_mov fun s₃ u₃ => wp_mov fun s₄ u₄ => wp_movi fun s₅ u₅ => WP.block_nil ?_
  have acc₁ : acc s₁ = acc s := by simp only [acc, v, u₁.gpr]
  have eax₁ : v s₁ .eax = q.toNat := by simp only [v, u₁.gpr, hq]
  have hmul := mul_le32 q (mw m 0)
  have acc₂ : acc s₂ = acc s + q.toNat * (mw m 0).toNat := by
    rw [a₂ (by rw [acc₁, eax₁]; omega_using [hmul, ha]), acc₁, eax₁]
  have memu : s₅.mem = s.mem.writeW (addr x o) q := by rw [u₅.mem, u₄.mem, u₃.mem, m₂, u₁.mem, hq]
  have wq : wv s₅.mem x o = q.toNat := by rw [memu, wv, VG.Proof.X25519.X86.wd_write_self]
  refine ⟨k₁.trans (k₂.trans ((VG.Proof.X25519.X86.updKeep u₃).trans
    ((VG.Proof.X25519.X86.updKeep u₄).trans (VG.Proof.X25519.X86.updKeep u₅)))), ?_, ?_⟩
  · rw [memu]
    exact VG.Proof.X25519.X86.frame_write1 (Frame.refl _ _) hfit (by omega_using [ho, hle]) (Nat.le_refl _)
      (Nat.le_refl _) _
  · rw [wq, ← acc₂]
    rw [← acc₂] at hz
    have h2 : acc s₅ = acc s₂ / 2 ^ 32 := by
      simp only [acc, v, u₅.gpr, u₅.other .ebx (by decide), u₅.other .ecx (by decide), u₄.gpr,
        u₄.other .ebx (by decide), u₃.gpr, u₃.other .ebp (by decide), VG.Proof.X25519.X86.toNat_zero32]
      have := (s₂.gpr .ebx).isLt
      omega_using [this]
    rw [h2]
    exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hz)

/-- `colDigitW`: `colDigit`, with `-m⁻¹` and `m_0` from the working space. -/
theorem colDigitW_ok {W : Nat} {cl : Bool} {x : BitVec 32} {s : State} (hc : Ctx W x s cl) {k m o : Nat}
    (hM : MulOk k m) (hk : k ≤ 9) (hMod : ModIn s.mem x k m) (hm0 : mw m 0 ≠ 0) (ho : o + 4 ≤ modAt k)
    (ha : acc s < 2 ^ 72) :
    WP isa (.block (colDigitW k o)) s fun u => Keep s u ∧ Frame [sub x o 4] s.mem u.mem ∧
      2 ^ 32 * acc u = acc s + wv u.mem x o * (mw m 0).toNat := by
  have hk0 := hM.k0
  have hle := modAt_le hk hk0
  have hs : acc s % 2 ^ 32 = v s .ebx % 2 ^ 32 := by
    simp only [acc, Nat.add_assoc]
    rw [show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 from rfl, Nat.mul_assoc, ← Nat.mul_add, Nat.add_mul_mod_self_left]
  have hz := digit_zero hs (minv32_mod hM)
  rw [← mw_zero] at hz
  unfold colDigitW
  refine wp_mov fun t₁ r₁ => ?_
  simp only [List.cons_append, List.nil_append]
  have kt₁ := VG.Proof.X25519.X86.updKeep r₁
  have hinv : readSrc t₁ (.mem (Impl.X25519.X86.sc (modAt k + 8 * k))) = some (minv32 (mod k m)) := by
    rw [VG.Proof.X25519.X86.readSrc_sc (kt₁.ctx hc) (by omega_using [hle]), r₁.mem, hMod.inv]
  refine wp_movS hinv fun t₂ r₂ _ => wp_mul fun t₃ m₃ => ?_
  have k₃ : Keep t₂ t₃ := ⟨m₃.other _ (by decide) (by decide), m₃.other _ (by decide) (by decide),
    m₃.other _ (by decide) (by decide), m₃.rd, m₃.wr⟩
  have kt : Keep s t₃ := kt₁.trans ((VG.Proof.X25519.X86.updKeep r₂).trans k₃)
  have mt : t₃.mem = s.mem := by rw [m₃.mem, r₂.mem, r₁.mem]
  have at_ : acc t₃ = acc s := by
    rw [← VG.Proof.X25519.X86.updAcc r₁]
    simp only [acc, v, m₃.other .ebx (by decide) (by decide), m₃.other .ecx (by decide) (by decide),
      m₃.other .ebp (by decide) (by decide), r₂.other .ebx (by decide), r₂.other .ecx (by decide),
      r₂.other .ebp (by decide)]
  have hv : (t₃.gpr .eax).toNat = v s .ebx * (minv32 (mod k m)).toNat % 2 ^ 32 := by
    rw [m₃.eax, BitVec.toNat_ofNat, r₂.other .eax (by decide), r₁.gpr, r₂.gpr]
  refine WP.mono (colShiftW_ok (kt.ctx hc) rfl hk hk0 (by rw [mt]; exact hMod) hm0 ho (by rw [at_]; exact ha)
    (by rw [at_, hv]; exact hz)) fun u ⟨K, F, E⟩ => ⟨kt.trans K, ?_, ?_⟩
  · rw [← mt]; exact F
  · rw [← at_]; exact E

/-- `ModIn` and its bounds, as the columns need them. -/
structure ModOk (mem : Mem) (x : BitVec 32) (k m : Nat) : Prop where
  mod : ModIn mem x k m
  m0 : mw m 0 ≠ 0
  k9 : k ≤ 9

theorem ModOk.frame {mem mem' : Mem} {x : BitVec 32} {k m o n : Nat} (h : ModOk mem x k m)
    (hf : Frame [sub x o n] mem mem') (hx : x.toNat + 4096 ≤ 2 ^ 32) (hk0 : 0 < k)
    (hon : o + n ≤ modAt k) : ModOk mem' x k m :=
  ⟨h.mod.frame hf hx h.k9 hk0 hon, h.m0, h.k9⟩

theorem lowColsW_ok {W : Nat} {cl : Bool} {x : BitVec 32} {s : State} (hc : Ctx W x s cl) {k m Q : Nat}
    (hM : MulOk k m) (hMo : ModOk s.mem x k m) (hQ : Q + 4 * (2 * k) ≤ modAt k) {ts : Nat → List Term}
    {f g : Nat → Nat} (hT : TermsOk s.mem x Q (2 * k) ts f g) (h0 : acc s = 0) : ∀ n, n ≤ 2 * k →
    WP isa (.block (lowColsW k m Q ts n)) s fun u => Keep s u ∧ Frame [sub x Q (4 * n)] s.mem u.mem ∧
      acc u < 2 ^ 40 ∧
      (2 ^ 32) ^ n * acc u = num (fun c => colAt f g (2 * k) c + colAt (qw u.mem x Q) (mn m) (2 * k) c) n
  | 0, _ => WP.block_nil ⟨Keep.refl _, Frame.refl _ _, by rw [h0]; decide, by rw [h0]; rfl⟩
  | n + 1, hn => by
    have hfit := hc.fit4
    have hk := hMo.k9
    have hk0 := hM.k0
    have hle := modAt_le hk hk0
    rw [lowColsW]
    refine WP.block_append (WP.mono (lowColsW_ok hc hM hMo hQ hT h0 n (by omega_using [hn]))
      fun s₁ ⟨k₁, f₁, b₁, e₁⟩ => ?_)
    have hMo₁ : ModOk s₁.mem x k m := hMo.frame f₁ hfit hk0 (by omega_using [hQ, hn])
    have hV : colv s₁.mem x (ts n) = colAt f g (2 * k) n := by
      rw [← hT.val n]
      exact VG.Proof.X25519.X86.colv_congr fun t ht d hd => by
        have h := hT.reads n t ht d hd
        exact VG.Proof.X25519.X86.wd_frame1 f₁ hfit (by omega_using [hQ, hn, hle]) h.1 (by omega_using [h, hn])
    have hr : ∀ t ∈ ts n ++ redTermsW k m Q (2 * k) n, ∀ d ∈ treads t, d + 4 ≤ 4096 := by
      intro t ht d hd
      rcases List.mem_append.mp ht with ht | ht
      · exact (hT.reads n t ht d hd).1
      · rcases redTermsW_reads ht hd with ⟨i, _, hi, _, rfl⟩ | ⟨j, hj, rfl⟩
        · omega_using [hi, hQ, hle]
        · omega_using [hj, hle]
    refine WP.block_append (WP.mono (VG.Proof.X25519.X86.terms_ok (k₁.ctx hc) _ hr) fun s₂ ⟨a₂, k₂, m₂⟩ => ?_)
    have hVle := colAt_le hT.hf hT.hg (2 * k) n
    have hRle : colv s₁.mem x (redTermsW k m Q (2 * k) n) ≤ 2 * k * 2 ^ 64 := by
      rw [redTermsW_colv hMo₁.mod]
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_of_eq (redTerms_colv s₁.mem x Q m (2 * k) n))
        (colAt_red_le s₁.mem x Q m (2 * k) n))
    rw [colv_append, hV] at a₂
    have e₂ := a₂ (by omega_using [hVle, hRle, b₁, hk])
    refine WP.mono (colDigitW_ok (k₂.ctx (k₁.ctx hc)) hM hk (o := Q + 4 * n) (by rw [m₂]; exact hMo₁.mod) hMo.m0
      (by omega_using [hQ, hn]) (by rw [e₂]; omega_using [hVle, hRle, b₁, hk])) fun s₃ ⟨k₃, f₃, e₃⟩ => ?_
    rw [m₂] at f₃
    have hq : ∀ i < n, qw s₃.mem x Q i = qw s₁.mem x Q i := fun i hi => congrArg BitVec.toNat
      (VG.Proof.X25519.X86.wd_frame1 f₃ hfit (by omega_using [hQ, hn, hle]) (by omega_using [hQ, hn, hi, hle])
        (by omega_using [hi]))
    have hMo₃ : ModOk s₃.mem x k m := hMo₁.frame f₃ hfit hk0 (by omega_using [hQ, hn])
    have hR : colv s₃.mem x (redTerms Q m (2 * k) n) = colv s₁.mem x (redTerms Q m (2 * k) n) :=
      VG.Proof.X25519.X86.colv_congr fun t ht d hd => by
        obtain ⟨i, hi, hi', _, rfl⟩ := redTerms_reads ht hd
        exact VG.Proof.X25519.X86.wd_frame1 f₃ hfit (by omega_using [hQ, hn, hle]) (by omega_using [hQ, hi', hle])
          (by omega_using [hi])
    have hC := redTerms_colv s₃.mem x Q m (2 * k) n
    rw [ite_eq_left (show n < 2 * k by omega_using [hn]), hR, ← redTermsW_colv hMo₁.mod] at hC
    have hCle := colAt_red_le s₃.mem x Q m (2 * k) n
    refine ⟨k₁.trans (k₂.trans k₃), ?_, ?_, ?_⟩
    · exact (VG.Proof.X25519.X86.frameWiden f₁ hfit (Nat.le_refl _) (by omega_using []) (by omega_using [hQ, hn, hle])).trans
        (VG.Proof.X25519.X86.frameWiden f₃ hfit (by omega_using []) (by omega_using []) (by omega_using [hQ, hn, hle]))
    · rw [e₂] at e₃
      change _ + wv s₃.mem x (Q + 4 * n) * _ = colAt (qw s₃.mem x Q) (mn m) (2 * k) n at hC
      omega_using [e₃, hC, hCle, hVle, b₁, hk]
    · rw [num_succ, Nat.pow_succ (2 ^ 32) n]
      have hnum : num (fun c => colAt f g (2 * k) c + colAt (qw s₃.mem x Q) (mn m) (2 * k) c) n =
          num (fun c => colAt f g (2 * k) c + colAt (qw s₁.mem x Q) (mn m) (2 * k) c) n :=
        num_congr fun c hc' => congrArg _ (colAt_congr fun i hi => hq i (by omega_using [hi, hc']))
      rw [hnum]
      exact low_arith e₃ e₂ hC e₁

theorem highColsW_ok {W : Nat} {cl : Bool} {x : BitVec 32} {s : State} (hc : Ctx W x s cl) {k m Q : Nat}
    (hMo : ModOk s.mem x k m) (hk0 : 0 < k) (hQ : Q + 4 * (2 * k) ≤ modAt k) {ts : Nat → List Term}
    {f g : Nat → Nat} (hT : TermsOk s.mem x Q (2 * k) ts f g) (ha : acc s < 2 ^ 40) :
    WP isa (.block (highColsW k m Q ts)) s fun u => Keep s u ∧ Frame [sub x Q (4 * (2 * k))] s.mem u.mem ∧
      num (qw u.mem x Q) (2 * k) + (2 ^ 32) ^ (2 * k) * acc u =
        acc s + num (fun j => colAt f g (2 * k) (2 * k + j) + colAt (qw s.mem x Q) (mn m) (2 * k) (2 * k + j)) (2 * k) := by
  have hk := hMo.k9
  have hle := modAt_le hk hk0
  have hV : ∀ j, colv s.mem x (ts (2 * k + j) ++ redTermsW k m Q (2 * k) (2 * k + j)) =
      colAt f g (2 * k) (2 * k + j) + colAt (qw s.mem x Q) (mn m) (2 * k) (2 * k + j) := fun j => by
    have h := redTerms_colv s.mem x Q m (2 * k) (2 * k + j)
    rw [ite_eq_right (by omega_using []), Nat.add_zero] at h
    rw [colv_append, hT.val, redTermsW_colv hMo.mod, h]
  unfold highColsW
  refine WP.mono (VG.Proof.X25519.X86.cols_ok70 hc _ (2 * k) (by omega_using [hQ, hle]) ?_ ?_ ha)
    fun u ⟨K, F, E, _⟩ => ⟨K, F, ?_⟩
  · intro j hj t ht d hd
    rcases List.mem_append.mp ht with ht | ht
    · have h := hT.reads _ t ht d hd
      exact ⟨h.1, by omega_using [h, hj]⟩
    · rcases redTermsW_reads ht hd with ⟨i, _, hi, hi', rfl⟩ | ⟨i, hi, rfl⟩
      · exact ⟨by omega_using [hi, hQ, hle], by omega_using [hi']⟩
      · exact ⟨by omega_using [hi, hle], by omega_using [hQ, hj]⟩
  · intro j _
    rw [hV]
    have h1 := colAt_le hT.hf hT.hg (2 * k) (2 * k + j)
    have h2 := colAt_red_le s.mem x Q m (2 * k) (2 * k + j)
    omega_using [h1, h2, hk]
  · simp only [hV] at E
    exact E

/-- The columns, the modulus in the working space. -/
theorem allColsW_ok {W : Nat} {cl : Bool} {x : BitVec 32} {s : State} (hc : Ctx W x s cl) {k m Q : Nat}
    (hM : MulOk k m) (hMo : ModOk s.mem x k m) (hQ : Q + 4 * (2 * k) ≤ modAt k) {ts : Nat → List Term}
    {f g : Nat → Nat} (hT : TermsOk s.mem x Q (2 * k) ts f g) (h0 : acc s = 0) :
    WP isa (.block (lowColsW k m Q ts (2 * k) ++ highColsW k m Q ts)) s fun u =>
      Keep s u ∧ Frame [sub x Q (4 * (2 * k))] s.mem u.mem ∧
      ∃ U, U < (2 ^ 32) ^ (2 * k) ∧
        (2 ^ 32) ^ (2 * k) * (num (qw u.mem x Q) (2 * k) + (2 ^ 32) ^ (2 * k) * acc u) =
          num f (2 * k) * num g (2 * k) + U * m := by
  have hfit := hc.fit4
  have hle := modAt_le hMo.k9 hM.k0
  refine WP.block_append (WP.mono (lowColsW_ok (f := f) (g := g) hc hM hMo hQ hT h0 (2 * k) (Nat.le_refl _))
    fun s₁ ⟨k₁, f₁, b₁, e₁⟩ => ?_)
  refine WP.mono (highColsW_ok (k₁.ctx hc) (hMo.frame f₁ hfit hM.k0 hQ) hM.k0 hQ
    (hT.frame hfit (by omega_using [hQ, hle]) f₁) b₁)
    fun u ⟨k₂, f₂, e₂⟩ => ⟨k₁.trans k₂, f₁.trans f₂, num (qw s₁.mem x Q) (2 * k),
      VG.Proof.X25519.X86.num_lt fun i _ => wv_lt32 _ _ _, ?_⟩
  have hsum : num (fun c => colAt f g (2 * k) c + colAt (qw s₁.mem x Q) (mn m) (2 * k) c) (2 * (2 * k)) =
      num f (2 * k) * num g (2 * k) + num (qw s₁.mem x Q) (2 * k) * m := by
    rw [num_add, num_colAt, num_colAt, num_mn, Nat.mod_eq_of_lt (by rw [← Nat.mul_assoc]; exact hM.m_lt)]
  rw [Nat.two_mul (2 * k), num_split] at hsum
  exact cols_arith e₁ e₂ hsum

theorem montColsW_ok {s : State} {base : Addr} (hb : Bx s base 8192) {k m : Nat} (hM : MulOk k m) (hk : k ≤ 9)
    (hMo : ModOk s.mem (s.gpr .ebp) k m)
    {ts : Nat → List Term} {f g : Nat → Nat}
    (hT : TermsOk s.mem (s.gpr .ebp) (own k + 4 * (2 * k)) (2 * k) ts f g) (hg : num g (2 * k) < m) :
    WP isa (.block (montColsW k m ts)) s fun u =>
      Outside base (own k + 4 * (2 * k)) (8 * k + 4) s.mem u.mem ∧ Keeps [.eax, .ebx, .ecx, .edx, .edi] s u ∧
      val32 u.mem base (own k + 4 * (2 * k)) (2 * k + 1) < 2 * m ∧
      ∃ U, 2 ^ (32 * (2 * k)) * val32 u.mem base (own k + 4 * (2 * k)) (2 * k + 1) =
        num f (2 * k) * num g (2 * k) + U * m := by
  have hn := hb.nowrap
  have hown := own_le hk
  have hk0 := hM.k0
  have hx := hb.ebp_toNat
  generalize hQ : own k + 4 * (2 * k) = Q at hT ⊢
  have hQ' : Q + 4 * (2 * k) + 4 ≤ 4096 := by omega_using [hQ, hown, hk0]
  unfold montColsW
  rw [hQ]
  refine wp_mov fun s₁ u₁ => ?_
  have hc₁ : Ctx 8192 (s.gpr .ebp) s₁ false :=
    ⟨u₁.gpr, by rw [hx]; exact hn, by
      change (⟨(s.gpr .ebp).setWidth 64, 8192⟩ : Region) ∈ s₁.wr
      rw [u₁.wr, hb.ebp]; exact hb.wr, by decide, nofun⟩
  refine WP.block_append (WP.mono VG.Proof.X25519.X86.zeroAcc_ok fun s₂ ⟨k₂, m₂, a₂⟩ => ?_)
  have mem₂ : s₂.mem = s.mem := m₂.trans u₁.mem
  have hMQ : Q + 4 * (2 * k) ≤ modAt k := by rw [modAt_eq]; omega_using [hQ]
  refine WP.block_append (WP.mono (allColsW_ok (f := f) (g := g) (k₂.ctx hc₁) hM (by rw [mem₂]; exact hMo) hMQ
    (by rw [mem₂]; exact hT) a₂) fun s₄ ⟨k₄, f₄, U, hUlt, hres⟩ => ?_)
  have hc₄ := k₄.ctx (k₂.ctx hc₁)
  have hfit := hc₁.fit4
  refine wp_stm hc₄.edi (hc₄.inW4 (d := own k + 16 * k) (by omega_using [hQ, hQ']) (by decide)) fun s₅ u₅ => ?_
  refine wp_mov fun u u₆ => WP.block_nil ?_
  have hFlt := VG.Proof.X25519.X86.num_lt (n := 2 * k) fun i _ => hT.hf i
  have hlt := cols_lt hres hFlt hg hUlt
  have hm2 : m < (2 ^ 32) ^ (2 * k) := by rw [← Nat.pow_mul, ← Nat.mul_assoc]; exact hM.m_lt
  -- The carry is the accumulator's low word.
  have hacc : acc s₄ = v s₄ .ebx := by
    have h2 : acc s₄ < 2 := by
      refine Nat.lt_of_mul_lt_mul_left (a := (2 ^ 32) ^ (2 * k)) ?_
      generalize (2 ^ 32) ^ (2 * k) = P at hlt hm2 ⊢
      omega_using [hlt, hm2]
    simp only [acc] at h2 ⊢
    omega_using [h2]
  rw [hacc] at hres hlt
  have hQk : own k + 16 * k = Q + 4 * (2 * k) := by omega_using [hQ]
  rw [hQk] at u₅
  have f₅ : Frame [sub (s.gpr .ebp) (Q + 4 * (2 * k)) 4] s₄.mem s₅.mem := by
    rw [u₅.mem]
    exact VG.Proof.X25519.X86.frame_write1 (Frame.refl _ _) hfit (by omega_using [hQ']) (Nat.le_refl _) (Nat.le_refl _) _
  have hF : Frame [sub (s.gpr .ebp) Q (8 * k + 4)] s.mem s₅.mem := by
    rw [← mem₂]
    exact (VG.Proof.X25519.X86.frameWiden f₄ hfit (Nat.le_refl _) (by omega_using []) (by omega_using [hQ'])).trans
      (VG.Proof.X25519.X86.frameWiden f₅ hfit (by omega_using []) (by omega_using []) (by omega_using [hQ']))
  have hval : val32 u.mem base Q (2 * k + 1) =
      num (qw s₄.mem (s.gpr .ebp) Q) (2 * k) + (2 ^ 32) ^ (2 * k) * v s₄ .ebx := by
    have h := square_num_eq u.mem (x := s.gpr .ebp) (o := Q) (2 * k + 1) (by omega_using [hx, hn, hQ'])
    rw [hb.ebp] at h
    rw [← h, num_succ, u₆.mem]
    refine congr (congrArg _ (num_congr fun i hi => ?_)) ?_
    · exact congrArg BitVec.toNat (VG.Proof.X25519.X86.wd_frame1 f₅ hfit (by omega_using [hQ'])
        (by omega_using [hQ', hi]) (by omega_using [hi]))
    · rw [u₅.mem, wv, VG.Proof.X25519.X86.wd_write_self]
  have K₁₄ : Keep s₁ s₄ := k₂.trans k₄
  have edi₅ : s₅.gpr .edi = s.gpr .ebp := by rw [u₅.gpr, K₁₄.edi, u₁.gpr]
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, U, ?_⟩
  · rw [u₆.mem, ← hb.ebp]
    exact square_frame_outside (by omega_using [hx, hn, hQ']) (by omega_using []) hF
  · intro r hr
    cases r <;> simp at hr
    · rw [u₆.other _ (by decide), u₅.gpr, K₁₄.esp, u₁.other _ (by decide)]
    · rw [u₆.gpr, edi₅]
    · rw [u₆.other _ (by decide), u₅.gpr, K₁₄.esi, u₁.other _ (by decide)]
  · rw [u₆.rd, u₅.rd, K₁₄.rd, u₁.rd]
  · rw [u₆.wr, u₅.wr, K₁₄.wr, u₁.wr]
  · rw [hval]; exact hlt
  · rw [hval, Nat.pow_mul]; exact hres



/-- `ModIn`, at offsets of the working space at `base`. -/
structure ModInB (mem : Mem) (base : Addr) (k m : Nat) : Prop where
  w : ∀ j < 2 * k, mw m j ≠ 0 → w32 mem base (modAt k + 4 * j) = (mw m j).toNat
  inv : w32 mem base (modAt k + 8 * k) = (minv32 (mod k m)).toNat
  m0 : mw m 0 ≠ 0
  k9 : k ≤ 9
  k0 : 0 < k

theorem ModInB.outside {mem mem' : Mem} {base : Addr} {k m o n : Nat} (h : ModInB mem base k m)
    (hO : Outside base o n mem mem') (hb : base.toNat + 4096 ≤ 2 ^ 64)
    (hon : o + n ≤ modAt k ∨ modAt k + 8 * k + 4 ≤ o) : ModInB mem' base k m := by
  have hle := modAt_le h.k9 h.k0
  refine ⟨fun j hj hz => ?_, ?_, h.m0, h.k9, h.k0⟩
  · rw [hO.w32 (by omega_using [hon, hj]) (by omega_using [hj, hle, hb])]; exact h.w j hj hz
  · rw [hO.w32 (by omega_using [hon]) (by omega_using [hle, hb])]; exact h.inv

theorem ModInB.modOk {mem : Mem} {base : Addr} {k m : Nat} (h : ModInB mem base k m) {x : BitVec 32}
    (hx : x.setWidth 64 = base) (hfit : x.toNat + 4096 ≤ 2 ^ 32) : ModOk mem x k m := by
  have hle := modAt_le h.k9 h.k0
  refine ⟨⟨fun j hj hz => BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_⟩, h.m0, h.k9⟩
  · rw [← wv, square_wv_eq mem (by omega_using [hfit, hle, hj]), hx]; exact h.w j hj hz
  · rw [← wv, square_wv_eq mem (by omega_using [hfit, hle]), hx]; exact h.inv

theorem colsMulW_ok {s : State} {base : Addr} {k m pa pb : Nat} (hb : Bx s base 8192)
    (hMo : ModInB s.mem base k m)
    (hM : MulOk k m) (hk : k ≤ 9) (hpa : Ptr s .edi pa) (hpb : Ptr s .esi pb)
    (hL : MulLayB k 8192 pa pb (own k)) (hB : val32 s.mem base pb (2 * k) < m) :
    WP isa (.block (copyWords .edi (own k) (2 * k) ++ (copyWords .esi (tmpAt k) (2 * k) ++
      montColsW k m (mulTerms (own k) (tmpAt k) (2 * k))))) s fun u =>
      Outside base (own k) (24 * k + 4) s.mem u.mem ∧ Keeps [.eax, .ebx, .ecx, .edx, .edi] s u ∧
      val32 u.mem base (own k + 4 * (2 * k)) (2 * k + 1) < 2 * m ∧
      ∃ U, 2 ^ (32 * (2 * k)) * val32 u.mem base (own k + 4 * (2 * k)) (2 * k + 1) =
        val32 s.mem base pa (2 * k) * val32 s.mem base pb (2 * k) + U * m := by
  have hn := hb.nowrap
  have hown := own_le hk
  have hk0 := hM.k0
  have hLa := hL.pa; have hLb := hL.pb
  have htmp : tmpAt k = own k + 16 * k + 4 := by simp only [tmpAt]; omega_using []
  refine WP.block_append (WP.mono (copyWords_ok hb hpa (by decide) (N := 2 * k) (d := own k) hLa (by omega_using [hown])
    (2 * k) (Nat.le_refl _)) fun s₁ ⟨O₁, K₁, V₁⟩ => ?_)
  have hb₁ := hb.of_keeps K₁ (by decide)
  refine WP.block_append (WP.mono (copyWords_ok hb₁ (hpb.of_keeps K₁ (by decide) (by decide)) (by decide) (N := 2 * k)
    (d := tmpAt k) (by omega_using [hLb, htmp]) (by omega_using [hown, htmp]) (2 * k) (Nat.le_refl _))
    fun s₂ ⟨O₂, K₂, V₂⟩ => ?_)
  have hb₂ := hb₁.of_keeps K₂ (by decide)
  have ex := hb₂.ebp_toNat
  have hval : ∀ o, o + 4 * (2 * k) ≤ 4096 → num (qw s₂.mem (s₂.gpr .ebp) o) (2 * k) = val32 s₂.mem base o (2 * k) :=
    fun o ho => by rw [← hb₂.ebp]; exact square_num_eq _ _ (by omega_using [ex, hn, ho])
  have hA₂ : val32 s₂.mem base (own k) (2 * k) = val32 s.mem base pa (2 * k) := by
    rw [O₂.val32 (by omega_using [htmp]) (by omega_using [hown, hn]), square_val_congr _ V₁]
  have hB₂ : val32 s₂.mem base (tmpAt k) (2 * k) = val32 s.mem base pb (2 * k) := by
    rw [square_val_congr _ V₂, O₁.val32 (by omega_using [hLb]) (by omega_using [hown, hn, hLb])]
  have hT : TermsOk s₂.mem (s₂.gpr .ebp) (own k + 4 * (2 * k)) (2 * k) (mulTerms (own k) (tmpAt k) (2 * k))
      (qw s₂.mem (s₂.gpr .ebp) (own k)) (qw s₂.mem (s₂.gpr .ebp) (tmpAt k)) :=
    mulTerms_ok (Nat.le_refl _) (by omega_using [htmp]) (by omega_using [htmp, hown, hk0])
  have hMo₂ : ModOk s₂.mem (s₂.gpr .ebp) k m :=
    ((hMo.outside O₁ (by omega_using [hn]) (.inl (by rw [modAt_eq]; omega_using [hLa]))).outside O₂
      (by omega_using [hn]) (.inl (by rw [modAt_eq, htmp]; omega_using []))).modOk hb₂.ebp (by omega_using [ex, hn])
  refine WP.mono (montColsW_ok hb₂ hM hk hMo₂ hT (by rw [hval (tmpAt k) (by omega_using [htmp, hown, hk0]), hB₂]; exact hB))
    fun u ⟨O, K, H, U, E⟩ => ⟨?_, ?_, H, U, ?_⟩
  · have o₁ : Outside base (own k) (24 * k + 4) s.mem s₁.mem := O₁.mono (Nat.le_refl _) (by omega_using [])
    have o₂ : Outside base (own k) (24 * k + 4) s₁.mem s₂.mem := O₂.mono (by omega_using [htmp]) (by omega_using [htmp])
    exact (o₁.trans o₂).trans (O.mono (by omega_using []) (by omega_using []))
  · exact ((K₁.trans K₂).mono (by decide)).trans K
  · rw [E, hval (own k) (by omega_using [hown]), hval (tmpAt k) (by omega_using [htmp, hown, hk0]), hA₂, hB₂]

theorem colsSquareW_ok {s : State} {base : Addr} {k m pa : Nat} (hb : Bx s base 8192)
    (hMo : ModInB s.mem base k m)
    (hM : MulOk k m) (hk : k ≤ 9) (hpa : Ptr s .edi pa) (hLa : pa + 4 * (2 * k) ≤ own k)
    (hB : val32 s.mem base pa (2 * k) < m) :
    WP isa (.block (copyWords .edi (own k) (2 * k) ++ montColsW k m (sqTerms (own k) (2 * k)))) s fun u =>
      Outside base (own k) (24 * k + 4) s.mem u.mem ∧ Keeps [.eax, .ebx, .ecx, .edx, .edi] s u ∧
      val32 u.mem base (own k + 4 * (2 * k)) (2 * k + 1) < 2 * m ∧
      ∃ U, 2 ^ (32 * (2 * k)) * val32 u.mem base (own k + 4 * (2 * k)) (2 * k + 1) =
        val32 s.mem base pa (2 * k) * val32 s.mem base pa (2 * k) + U * m := by
  have hn := hb.nowrap
  have hown := own_le hk
  refine WP.block_append (WP.mono (copyWords_ok hb hpa (by decide) (N := 2 * k) (d := own k) hLa (by omega_using [hown])
    (2 * k) (Nat.le_refl _)) fun s₁ ⟨O₁, K₁, V₁⟩ => ?_)
  have hb₁ := hb.of_keeps K₁ (by decide)
  have ex := hb₁.ebp_toNat
  have hval : num (qw s₁.mem (s₁.gpr .ebp) (own k)) (2 * k) = val32 s.mem base pa (2 * k) := by
    rw [← square_val_congr _ V₁, ← hb₁.ebp]
    exact square_num_eq _ _ (by omega_using [ex, hn, hown])
  have hT : TermsOk s₁.mem (s₁.gpr .ebp) (own k + 4 * (2 * k)) (2 * k) (sqTerms (own k) (2 * k))
      (qw s₁.mem (s₁.gpr .ebp) (own k)) (qw s₁.mem (s₁.gpr .ebp) (own k)) :=
    sqTerms_ok (Nat.le_refl _) (by omega_using [hown])
  have hMo₁ : ModOk s₁.mem (s₁.gpr .ebp) k m :=
    (hMo.outside O₁ (by omega_using [hn]) (.inl (by rw [modAt_eq]; omega_using [hLa]))).modOk hb₁.ebp
      (by omega_using [ex, hn])
  refine WP.mono (montColsW_ok hb₁ hM hk hMo₁ hT (by rw [hval]; exact hB)) fun u ⟨O, K, H, U, E⟩ => ⟨?_, ?_, H, U, ?_⟩
  · have o₁ : Outside base (own k) (24 * k + 4) s.mem s₁.mem := O₁.mono (Nat.le_refl _) (by omega_using [])
    exact o₁.trans (O.mono (by omega_using []) (by omega_using []))
  · exact (K₁.mono (by decide)).trans K
  · rw [E, hval]


/-! ## The shared product's entry

`mulCoreFn` runs from a call in `mulFnW`, whose four arguments are a word
further up the stack: its arguments `i` are `arg t (i + 1)` (`PreW`). -/

/-- `Pre`, for arguments a word further up the stack. -/
structure PreW (k : Nat) (t : State) : Prop where
  rd : t.rd = [⟨argAddr t 1, 16⟩]
  wr : t.wr = [⟨(arg t 1).setWidth 64, 8192⟩]
  ws_fit : (arg t 1).toNat + 8192 ≤ 2 ^ 32
  sp_fit : (t.gpr .esp).toNat + 24 ≤ 2 ^ 32
  args_ws : Region.Disjoint ⟨argAddr t 1, 16⟩ ⟨(arg t 1).setWidth 64, 8192⟩
  ret_ws : Region.Disjoint ⟨(t.gpr .esp).setWidth 64, 4⟩ ⟨(arg t 1).setWidth 64, 8192⟩
  k0 : 0 < k
  k9 : k ≤ 9
  fo : (arg t 2).toNat + 8 * k ≤ own k
  fa : (arg t 3).toNat + 8 * k ≤ own k
  fb : (arg t 4).toNat + 8 * k ≤ own k

section
variable {k : Nat} {s : State}

theorem PreW.argAddr_eq (hp : PreW k s) {i : Nat} (hi : i < 4) :
    argAddr s (i + 1) = argAddr s 1 + BitVec.ofNat 64 (4 * i) := by
  have := hp.sp_fit
  change addr (s.gpr .esp) (4 + 4 * (i + 1)) = addr (s.gpr .esp) (4 + 4 * 1) + _
  rw [addr_eq (by omega_using [hi, this]), addr_eq (by omega_using [this]), BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2; omega_arith

theorem PreW.arg_contains (hp : PreW k s) {i : Nat} (hi : i < 4) :
    (⟨argAddr s 1, 16⟩ : Region).Contains (argAddr s (i + 1)) 4 := by
  rw [hp.argAddr_eq hi]; exact Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])

/-- An argument, in a state with the stack pointer and the readable regions
of `s`, whose memory differs from `s`'s only within the working space. -/
theorem PreW.readArg (hp : PreW k s) {t : State} (hsp : t.gpr .esp = s.gpr .esp) (hrd : t.rd = s.rd)
    (hf : Frame [⟨(arg s 1).setWidth 64, 8192⟩] s.mem t.mem) {i : Nat} (hi : i < 4) :
    readSrc t (.mem (at_ .esp (4 + 4 * (i + 1)))) = some (arg s (i + 1)) := by
  show t.load32 (t.ea (at_ .esp (4 + 4 * (i + 1)))) = _
  obtain hea : t.ea (at_ .esp (4 + 4 * (i + 1))) = argAddr s (i + 1) := by
    change addr (t.gpr .esp) (4 + 4 * (i + 1)) = addr (s.gpr .esp) (4 + 4 * (i + 1)); rw [hsp]
  rw [hea, State.load32, ite_eq_left_iff.mpr fun h => absurd ⟨_, by rw [hrd, hp.rd]; simp, hp.arg_contains hi⟩ h]
  refine congrArg some ?_
  exact hf.readW (hp.arg_contains hi) (fun r hr => by rw [List.mem_singleton.mp hr]; exact hp.args_ws)
    (by decide)

theorem mulEntryW_ok (hp : PreW k s) :
    WP isa (.block (mulEntryW k)) s fun u =>
      Bx u ((arg s 1).setWidth 64) 8192 ∧ Ptr u .esi (arg s 4).toNat ∧ Ptr u .edi (arg s 3).toNat ∧
      Keeps [.eax, .esi, .edi, .ebp] s u ∧ u.gpr .esp = s.gpr .esp ∧
      Outside ((arg s 1).setWidth 64) (saveAt k) 16 s.mem u.mem ∧
      w32 u.mem ((arg s 1).setWidth 64) (saveAt k) = (s.gpr .ebx).toNat ∧
      w32 u.mem ((arg s 1).setWidth 64) (saveAt k + 4) = (s.gpr .esi).toNat ∧
      w32 u.mem ((arg s 1).setWidth 64) (saveAt k + 8) = (s.gpr .edi).toNat ∧
      w32 u.mem ((arg s 1).setWidth 64) (saveAt k + 12) = (s.gpr .ebp).toNat := by
  have hn := hp.ws_fit
  obtain hws : ((arg s 1).setWidth 64).toNat = (arg s 1).toNat := by simp only [BitVec.toNat_setWidth]; omega_arith
  obtain hn' : ((arg s 1).setWidth 64).toNat + 8192 ≤ 2 ^ 32 := by rw [hws]; exact hn
  obtain ⟨hsv, -⟩ := saveAt_le hp.k0 hp.k9
  obtain hwr : ∀ {t : State}, t.wr = s.wr → ∀ {d}, d + 4 ≤ 8192 → InRegions t.wr (off ((arg s 1).setWidth 64) d) 4 :=
    fun {t} ht {d} hd => ⟨_, by rw [ht, hp.wr]; exact List.mem_singleton_self _,
      Offset.contains_base _ hd (by omega_using [hd])⟩
  simp only [mulEntryW]
  refine wp_movS (hp.readArg rfl rfl (Frame.refl _ _) (i := 0) (by decide)) fun s₁ u₁ _ => ?_
  refine wp_storeS (ea_base u₁.gpr hn (d := saveAt k) (by omega_using [hsv])) (hwr u₁.wr (by omega_using [hsv])) fun s₂ m₂ => ?_
  refine wp_storeS (ea_base (by rw [m₂.gpr]; exact u₁.gpr) hn (d := saveAt k + 4) (by omega_using [hsv]))
    (hwr (by rw [m₂.wr, u₁.wr]) (by omega_using [hsv])) fun s₃ m₃ => ?_
  refine wp_storeS (ea_base (by rw [m₃.gpr, m₂.gpr]; exact u₁.gpr) hn (d := saveAt k + 8) (by omega_using [hsv]))
    (hwr (by rw [m₃.wr, m₂.wr, u₁.wr]) (by omega_using [hsv])) fun s₄ m₄ => ?_
  refine wp_storeS (ea_base (by rw [m₄.gpr, m₃.gpr, m₂.gpr]; exact u₁.gpr) hn (d := saveAt k + 12) (by omega_using [hsv]))
    (hwr (by rw [m₄.wr, m₃.wr, m₂.wr, u₁.wr]) (by omega_using [hsv])) fun s₅ m₅ => ?_
  obtain g₅ : s₅.gpr = s₁.gpr := by rw [m₅.gpr, m₄.gpr, m₃.gpr, m₂.gpr]
  obtain hm₅ : s₅.mem = ((((s.mem.writeW (off ((arg s 1).setWidth 64) (saveAt k)) (s.gpr .ebx)).writeW
      (off ((arg s 1).setWidth 64) (saveAt k + 4)) (s.gpr .esi)).writeW (off ((arg s 1).setWidth 64) (saveAt k + 8)) (s.gpr .edi)).writeW
      (off ((arg s 1).setWidth 64) (saveAt k + 12)) (s.gpr .ebp)) := by
    rw [m₅.mem, m₄.mem, m₃.mem, m₂.mem, m₄.gpr, m₃.gpr, m₂.gpr, u₁.mem, u₁.other .ebx (by decide),
      u₁.other .esi (by decide), u₁.other .edi (by decide), u₁.other .ebp (by decide)]
  obtain O₅ : Outside ((arg s 1).setWidth 64) (saveAt k) 16 s.mem s₅.mem := by
    rw [hm₅]
    exact (((writeW32_outside _ _ _ (by omega_using [hsv])).mono (Nat.le_refl _) (by omega_using [])).trans
      ((writeW32_outside _ _ _ (by omega_using [hsv])).mono (by omega_using []) (by omega_using []))).trans
      (((writeW32_outside _ _ _ (by omega_using [hsv])).mono (by omega_using []) (by omega_using [])).trans
      ((writeW32_outside _ _ _ (by omega_using [hsv])).mono (by omega_using []) (by omega_using [])))
  obtain F₅ := Outside.frame O₅ (size := 8192) (by omega_using [hsv])
  obtain esp₅ : s₅.gpr .esp = s.gpr .esp := by rw [g₅, u₁.other _ (by decide)]
  obtain rd₅ : s₅.rd = s.rd := by rw [m₅.rd, m₄.rd, m₃.rd, m₂.rd, u₁.rd]
  obtain wr₅ : s₅.wr = s.wr := by rw [m₅.wr, m₄.wr, m₃.wr, m₂.wr, u₁.wr]
  refine wp_movS rfl fun s₆ u₆ _ => ?_
  refine wp_movS (hp.readArg (by rw [u₆.other _ (by decide), esp₅]) (by rw [u₆.rd, rd₅])
    (by rw [u₆.mem]; exact F₅) (i := 3) (by decide)) fun s₇ u₇ _ => ?_
  refine wp_addS rfl fun s₈ u₈ _ => ?_
  refine wp_movS (hp.readArg (by rw [u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide), esp₅])
    (by rw [u₈.rd, u₇.rd, u₆.rd, rd₅]) (by rw [u₈.mem, u₇.mem, u₆.mem]; exact F₅) (i := 2) (by decide))
    fun s₉ u₉ _ => ?_
  refine wp_addS rfl fun s₁₀ u₁₀ _ => WP.block_nil ?_
  obtain mem₁₀ : s₁₀.mem = s₅.mem := by rw [u₁₀.mem, u₉.mem, u₈.mem, u₇.mem, u₆.mem]
  obtain ebp₁₀ : s₁₀.gpr .ebp = arg s 1 := by
    rw [u₁₀.other _ (by decide), u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide), u₆.gpr,
      g₅, u₁.gpr]
  obtain hof : ∀ x : BitVec 32, BitVec.ofNat 32 x.toNat = x := fun x => by simp
  obtain bx : Bx s₁₀ ((arg s 1).setWidth 64) 8192 := by
    refine ⟨by rw [ebp₁₀], by rw [u₁₀.wr, u₉.wr, u₈.wr, u₇.wr, u₆.wr, wr₅, hp.wr]; exact List.mem_singleton_self _, ?_⟩
    exact hn'
  refine ⟨bx, ?_, ?_, ?_, ?_, by rw [mem₁₀]; exact O₅, ?_, ?_, ?_, ?_⟩
  · change s₁₀.gpr .esi = s₁₀.gpr .ebp + _
    rw [ebp₁₀, hof, u₁₀.other _ (by decide), u₉.other _ (by decide), u₈.gpr, u₇.gpr, u₇.other _ (by decide),
      u₆.gpr, g₅, u₁.gpr, BitVec.add_comm]
  · change s₁₀.gpr .edi = s₁₀.gpr .ebp + _
    rw [ebp₁₀, hof, u₁₀.gpr, u₉.gpr, u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide),
      u₆.gpr, g₅, u₁.gpr, BitVec.add_comm]
  · refine ⟨fun r hr => ?_, by rw [u₁₀.rd, u₉.rd, u₈.rd, u₇.rd, u₆.rd, rd₅], by rw [u₁₀.wr, u₉.wr, u₈.wr, u₇.wr, u₆.wr, wr₅]⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h1, h2, h3, h4⟩ := hr
    rw [u₁₀.other _ h3, u₉.other _ h3, u₈.other _ h2, u₇.other _ h2, u₆.other _ h4, g₅, u₁.other _ h1]
  · rw [u₁₀.other _ (by decide), u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide),
      u₆.other _ (by decide), esp₅]
  all_goals rw [mem₁₀, hm₅]
  · rw [w32_write_ne hn' (by omega_using [hsv]) (by omega_using [hsv]) (by omega_using []), w32_write_ne hn' (by omega_using [hsv]) (by omega_using [hsv]) (by omega_using []),
      w32_write_ne hn' (by omega_using [hsv]) (by omega_using [hsv]) (by omega_using []), w32_write_self]
  · rw [w32_write_ne hn' (by omega_using [hsv]) (by omega_using [hsv]) (by omega_using []), w32_write_ne hn' (by omega_using [hsv]) (by omega_using [hsv]) (by omega_using []),
      w32_write_self]
  · rw [w32_write_ne hn' (by omega_using [hsv]) (by omega_using [hsv]) (by omega_using []), w32_write_self]
  · rw [w32_write_self]

end

section
variable {s : State}

/-- `csubPre_ok`, for any source `y` of the words of `m` and the offset `O`
at `[esp + dOut]`: `diffsI`, `maskTop` and `outPtr`: the number `T` below `2m` at `src`
(`N` words and a top word), its difference with `m` at `tmp`, the mask in
`eax` selecting the one that is `T mod m`, and `ecx = ws + O` for the
offset `O` at `[esp + 8]`. -/
theorem csubPreG_ok {base : Addr} {size : Nat} (hb : Bx s base size) {m src tmp N : Nat} {O : BitVec 32}
    {y : Nat → Src} (hY : SrcOk y (fun j => mw m j) .eax base tmp N s) {dOut : Nat}
    {L : List Instr} {Q : State → Prop} (hN : 0 < N) (hm : m < 2 ^ (32 * N)) (hst : src + 4 * N + 4 ≤ tmp)
    (htmp : tmp + 4 * N ≤ size) (hT : val32 s.mem base src (N + 1) < 2 * m)
    (hO : ∀ t : State, t.gpr .esp = s.gpr .esp → t.rd = s.rd → Outside base tmp (4 * N) s.mem t.mem →
      readSrc t (.mem (at_ .esp dOut)) = some O)
    (hk : ∀ u, Keeps [.eax, .ecx] s u → Outside base tmp (4 * N) s.mem u.mem → Ptr u .ecx O.toNat →
      ∀ b : Bool, u.gpr .eax = (if b then BitVec.allOnes 32 else 0) →
      val32 u.mem base (if b then tmp else src) N = val32 s.mem base src (N + 1) % m → WP isa (.block L) u Q) :
    WP isa (.block (chainK .eax (fun j => .mem (bp (src + 4 * j))) .sub .sbb y (fun j => bp (tmp + 4 * j)) N ++
      (maskTop src N ++ (([.mov .ecx (.mem (at_ .esp dOut)), .alu .add .ecx (.reg .ebp)] : List Instr) ++ L)))) s Q := by
  have hn := hb.nowrap
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega_arith⟩
  have hX : SrcOk (fun j => .mem (bp (src + 4 * j))) (fun j => s.mem.readW (off base (src + 4 * j)) 32) .eax
      base tmp (N' + 1) s := fun j hj t ht hrd hwr O' => by
    dsimp only
    rw [readSrc_bp (hb.of_other ht (by decide) hwr) (d := src + 4 * j) (by omega_using [hst, htmp, hj]), Outside.readW32 O' (by omega_using [hst, hj]) (by omega_using [hn, hst, htmp, hj])]
  have hD : DstOk (fun j => bp (tmp + 4 * j)) .eax base tmp (N' + 1) s := fun j hj t ht hwr =>
    have hbt := hb.of_other ht (by decide) hwr
    ⟨hbt.ea (by omega_using [htmp, hj]), hbt.write (by omega_using [htmp, hj])⟩
  refine WP.block_append (WP.mono (chainKSub_ok hX hY hD (by omega_using [hn, htmp]) N' (Nat.le_refl _))
    fun s₁ ⟨O₁, ⟨c, hc, V₁⟩, K₁⟩ => ?_)
  have hb₁ := hb.of_keeps K₁ (by decide)
  refine WP.block_append (WP.mono (maskTop_ok hb₁ hc (src := src) (N := N' + 1) (by omega_using [hst, htmp]))
    fun s₂ ⟨M₂, mem₂, K₂⟩ => ?_)
  have hb₂ := hb₁.of_keeps K₂ (by decide)
  simp only [List.cons_append, List.nil_append]
  have K₂' : Keeps [.eax] s s₂ := K₁.trans K₂
  refine wp_movS (hO s₂ (K₂'.1 _ (by decide)) K₂'.2.1 (by rw [mem₂]; exact O₁)) fun s₃ u₃ _ => ?_
  refine wp_addS rfl fun s₄ u₄ _ => ?_
  have K₄ : Keeps [.eax, .ecx] s s₄ := ((K₂'.mono (rs' := [.eax, .ecx]) (by decide)).widen u₃.keeps).widen u₄.keeps
  have mem₄ : s₄.mem = s₁.mem := by rw [u₄.mem, u₃.mem, mem₂]
  refine hk s₄ K₄ (by rw [mem₄]; exact O₁) ?_ (!decide (w32 s₁.mem base (src + 4 * (N' + 1)) < c.toNat)) ?_ ?_
  · change s₄.gpr .ecx = s₄.gpr .ebp + _
    rw [u₄.gpr, u₄.other _ (by decide), u₃.gpr, u₃.other _ (by decide), BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.add_comm]
  · rw [u₄.other _ (by decide), u₃.other _ (by decide), M₂]
  · rw [mem₄]
    have top : w32 s₁.mem base (src + 4 * (N' + 1)) = w32 s.mem base (src + 4 * (N' + 1)) :=
      O₁.w32 (by omega_using [hst]) (by omega_using [hn, hst, htmp])
    have ev : val32 s.mem base src (N' + 1 + 1) =
        val32 s.mem base src (N' + 1) + 2 ^ (32 * (N' + 1)) * w32 s.mem base (src + 4 * (N' + 1)) :=
      val32_succ _ _ _ _
    have hsrc₁ : val32 s₁.mem base src (N' + 1) = val32 s.mem base src (N' + 1) := O₁.val32 (by omega_using [hst]) (by omega_using [hn, hst, htmp])
    rw [yVal_val32, yVal_mw, Nat.mod_eq_of_lt hm] at V₁
    rw [top, ev, ← csub_arith (X := 2 ^ (32 * (N' + 1))) hm (val32_lt _ _ _ _) (by rw [← ev]; exact hT)
      (b := c) (by rw [V₁])]
    cases hd : decide (w32 s.mem base (src + 4 * (N' + 1)) < c.toNat)
    · have : ¬ w32 s.mem base (src + 4 * (N' + 1)) < c.toNat := of_decide_eq_false hd
      simp only [Bool.not_false, ite_true, this, ite_false]
    · have : w32 s.mem base (src + 4 * (N' + 1)) < c.toNat := of_decide_eq_true hd
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, this, ite_true]
      exact hsrc₁

end


/-- `mulBody`'s columns, the modulus in the working space. -/
theorem mulBodyW_ok {s : State} {base : Addr} {k m pa pb : Nat} (hb : Bx s base 8192) (hMo : ModInB s.mem base k m)
    (hM : MulOk k m) (hpa : Ptr s .edi pa) (hpb : Ptr s .esi pb)
    (hL : MulLayB k 8192 pa pb (own k)) (hB : val32 s.mem base pb (2 * k) < m) :
    WP isa (.seq (.block [.alu .cmp .edi (.reg .esi)])
      (.ite .e (.block (copyWords .edi (own k) (2 * k) ++ montColsW k m (sqTerms (own k) (2 * k))))
        (.block (copyWords .edi (own k) (2 * k) ++ (copyWords .esi (tmpAt k) (2 * k) ++
          montColsW k m (mulTerms (own k) (tmpAt k) (2 * k))))))) s fun u =>
      Outside base (own k) (24 * k + 4) s.mem u.mem ∧ Keeps [.eax, .ebx, .ecx, .edx, .edi] s u ∧
      val32 u.mem base (own k + 4 * (2 * k)) (2 * k + 1) < 2 * m ∧
      ∃ U, 2 ^ (32 * (2 * k)) * val32 u.mem base (own k + 4 * (2 * k)) (2 * k + 1) =
        val32 s.mem base pa (2 * k) * val32 s.mem base pb (2 * k) + U * m := by
  have hk9 := hMo.k9
  refine WP.seq (wp_cmp fun t R _ Z => ?_)
  apply WP.block_nil
  have K := R.keeps []
  have hbt := hb.of_keeps K (by decide)
  have hpat : Ptr t .edi pa := hpa.of_keeps K (by decide) (by decide)
  have hMt : ModInB t.mem base k m := by rw [R.mem]; exact hMo
  refine WP.ite (s.gpr .edi - s.gpr .esi == 0) Z (fun h => ?_) (fun _ => ?_)
  · have hpaFit := hL.pa; have hpbFit := hL.pb
    have ho := own_le hk9
    have hab := square_pointer_eq (by omega_using [hpaFit, ho] : pa < 2 ^ 32)
      (by omega_using [hpbFit, ho] : pb < 2 ^ 32) hpa hpb h
    subst pa
    refine WP.mono (colsSquareW_ok hbt hMt hM hk9 hpat hpbFit (by rw [R.mem]; exact hB))
      fun u ⟨O, K', H, E⟩ => ?_
    rw [R.mem] at O E
    exact ⟨O, (K.mono (by decide)).trans K', H, E⟩
  · refine WP.mono (colsMulW_ok hbt hMt hM hk9 hpat (hpb.of_keeps K (by decide) (by decide)) hL
      (by rw [R.mem]; exact hB)) fun u ⟨O, K', H, E⟩ => ?_
    rw [R.mem] at O E
    exact ⟨O, (K.mono (by decide)).trans K', H, E⟩

section
variable {k : Nat} {s : State}

/-- The ranges `mulCoreFn` writes: `[o]` and its own working space. -/
abbrev outsW (k : Nat) (s : State) : List (Nat × Nat) := [((arg s 2).toNat, 8 * k), (own k, 64 * k)]

theorem PreW.outsW_le (hp : PreW k s) : ∀ r ∈ outsW k s, r.1 + r.2 ≤ 8192 := by
  have := hp.fo; have := saveAt_le hp.k0 hp.k9
  intro r hr
  simp only [outsW, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> dsimp only <;> omega_arith

theorem PreW.readArg' (hp : PreW k s) {t : State} (hsp : t.gpr .esp = s.gpr .esp) (hrd : t.rd = s.rd)
    (ho : Outs ((arg s 1).setWidth 64) (outsW k s) s.mem t.mem) {i : Nat} (hi : i < 4) :
    readSrc t (.mem (at_ .esp (4 + 4 * (i + 1)))) = some (arg s (i + 1)) :=
  hp.readArg hsp hrd (Outs.frame ho hp.outsW_le) hi

theorem ownW_mem (k : Nat) (s : State) : (own k, 64 * k) ∈ outsW k s := by simp
theorem oW_mem (k : Nat) (s : State) : ((arg s 2).toNat, 8 * k) ∈ outsW k s := by simp

theorem mulCoreFn_ok {m : Nat} (hM : MulOk k m) (hp : PreW k s) (hnp : p256Field k m = false)
    (hMod : ModInB s.mem ((arg s 1).setWidth 64) k m)
    (hB : val32 s.mem ((arg s 1).setWidth 64) (arg s 4).toNat (2 * k) < m) :
    WP isa (mulCoreFn k m) s fun u => abiPreserved s u ∧ Outs ((arg s 1).setWidth 64) (outsW k s) s.mem u.mem ∧
      val32 u.mem ((arg s 1).setWidth 64) (arg s 2).toNat (2 * k) < m ∧
      val32 u.mem ((arg s 1).setWidth 64) (arg s 2).toNat (2 * k) * 2 ^ (64 * k) % m =
        val32 s.mem ((arg s 1).setWidth 64) (arg s 3).toNat (2 * k) *
          val32 s.mem ((arg s 1).setWidth 64) (arg s 4).toNat (2 * k) % m := by
  have hk0 := hp.k0
  have ⟨hsv, hown⟩ := saveAt_le hp.k0 hp.k9
  have := hp.fo; have := hp.fa; have := hp.fb
  obtain hsv' : saveAt k = own k + 24 * k + 4 := by simp only [saveAt, tmpAt]; omega_arith
  obtain htmp : tmpAt k = own k + 16 * k + 4 := by simp only [tmpAt]; omega_arith
  simp only [mulCoreFn, List.append_assoc]
  refine WP.seq (WP.mono (mulEntryW_ok hp) fun s₁ ⟨bx₁, pb₁, pa₁, K₁, esp₁, O₁, v₁, v₂, v₃, v₄⟩ => ?_)
  have hn := bx₁.nowrap
  obtain hB₁ : val32 s₁.mem ((arg s 1).setWidth 64) (arg s 4).toNat (2 * k) < m := by
    rw [O₁.val32 (by omega_using [this, hsv']) (by omega_using [hown])]; exact hB
  obtain hL : MulLayB k 8192 (arg s 3).toNat (arg s 4).toNat (own k) := ⟨by omega_arith, by omega_arith, by omega_arith⟩
  have hMo₁ : ModInB s₁.mem ((arg s 1).setWidth 64) k m :=
    hMod.outside O₁ (by omega_using [hn]) (.inl (Nat.le_refl _))
  refine WP.seq (WP.mono (mulBodyW_ok bx₁ hMo₁ hM pa₁ pb₁ hL hB₁)
    fun s₂ ⟨O₂, K₂, T₂, U, hU⟩ => ?_)
  obtain bx₂ := bx₁.of_keeps K₂ (by decide)
  obtain W₂ : Outs ((arg s 1).setWidth 64) (outsW k s) s.mem s₂.mem :=
    (Outside.outs O₁ (ownW_mem k s) (by omega_using [hsv']) (by omega_using [hsv, hown])).trans
      (Outside.outs O₂ (ownW_mem k s) (by omega_using []) (by omega_using [hk0]))
  obtain K₁₂ : Keeps [.eax, .esi, .edi, .ebp, .ebx, .ecx, .edx] s s₂ := (K₁.mono (by decide)).widen K₂
  obtain hm : m < 2 ^ (32 * (2 * k)) := by rw [← Nat.mul_assoc]; exact hM.m_lt
  have hnp' : ¬ p256Field k m = true := by rw [hnp]; decide
  have hMo₂ : ModInB s₂.mem ((arg s 1).setWidth 64) k m :=
    hMo₁.outside O₂ (by omega_using [hn]) (.inl (by rw [modAt_eq]; omega_using []))
  rw [show diffsW k m (own k + 4 * (2 * k)) (tmpAt k) (2 * k) = chainK .eax
      (fun j => .mem (bp (own k + 4 * (2 * k) + 4 * j))) .sub .sbb
      (fun j => if mw m j = 0 then .imm 0 else .mem (bp (modAt k + 4 * j)))
      (fun j => bp (tmpAt k + 4 * j)) (2 * k) from rfl,
    show outPtrW = [.mov .ecx (.mem (at_ .esp 12)), .alu .add .ecx (.reg .ebp)] from rfl]
  have hY : SrcOk (fun j => if mw m j = 0 then .imm 0 else .mem (bp (modAt k + 4 * j))) (fun j => mw m j) .eax
      ((arg s 1).setWidth 64) (tmpAt k) (2 * k) s₂ := fun j hj t ht hrd hwr O' => by
    dsimp only
    by_cases hz : mw m j = 0
    · rw [ite_eq_left hz, hz]; rfl
    · rw [ite_eq_right hz, readSrc_bp (bx₂.of_other ht (by decide) hwr) (d := modAt k + 4 * j)
        (by have := modAt_le hp.k9 hk0; omega_using [this, hj, hown])]
      refine congrArg some (BitVec.eq_of_toNat_eq ?_)
      rw [← w32, O'.w32 (by rw [modAt_eq, htmp]; omega_using []) (by have := modAt_le hp.k9 hk0; omega_using [this, hj, hn])]
      exact hMo₂.w j hj hz
  refine csubPreG_ok bx₂ (src := own k + 4 * (2 * k)) (O := arg s 2) hY (by omega_using [hk0]) hm
    (by omega_using [htmp]) (by omega_using [hown, htmp]) T₂ (fun t hsp hrd O' => hp.readArg' (i := 1)
      (by rw [hsp, K₂.1 _ (by decide), esp₁]) (by rw [hrd, K₂.2.1, K₁.2.1])
      (W₂.trans (Outside.outs O' (ownW_mem k s) (by omega_using [htmp]) (by omega_using [hk0, htmp]))) (by decide))
    fun s₃ K₃ O₃ po₃ b mk₃ V => ?_
  obtain S₃ : Sel k m (own k + 4 * (2 * k)) ((arg s 1).setWidth 64) s₃.mem b := by
    rw [Sel, ite_eq_right hnp', V, O₃.val32 (by omega_using [htmp]) (by omega_using [hn, htmp, hown])]
  obtain V₃ : val32 s₃.mem ((arg s 1).setWidth 64) (own k + 4 * (2 * k)) (2 * k + 1) =
      val32 s₂.mem ((arg s 1).setWidth 64) (own k + 4 * (2 * k)) (2 * k + 1) :=
    O₃.val32 (by omega_using [htmp]) (by omega_using [hn, htmp, hown])
  rw [show selectsP (own k + 4 * (2 * k)) (tmpAt k) (2 * k) = csubSel k m (own k + 4 * (2 * k)) by
    simp only [csubSel, hnp, Bool.false_eq_true, ite_false]]
  obtain bx₃ := bx₂.of_keeps K₃ (by decide)
  obtain W₃ : Outs ((arg s 1).setWidth 64) (outsW k s) s.mem s₃.mem := W₂.trans (Outside.outs O₃ (ownW_mem k s) (by omega_using [htmp]) (by omega_using [hk0, htmp]))
  -- The save slots are as the entry wrote them.
  obtain sv₃ : ∀ d, saveAt k ≤ d → d + 4 ≤ saveAt k + 16 →
      s₃.mem.readW (off ((arg s 1).setWidth 64) d) 32 = s₁.mem.readW (off ((arg s 1).setWidth 64) d) 32 := fun d h1 h2 => by
    rw [Outside.readW32 O₃ (by omega_using [hsv', htmp, h1]) (by omega_using [hown, hsv', h2]), Outside.readW32 O₂ (by omega_using [hsv', h1]) (by omega_using [hown, hsv', h2])]
  simp only [mulRestoreSI, List.cons_append, List.nil_append]
  refine wp_movS (readSrc_bp bx₃ (d := saveAt k + 4) (by omega_using [hown, hsv'])) fun s₄ u₄ _ => ?_
  obtain bx₄ := bx₃.of_keeps u₄.keeps (by decide)
  refine wp_movS (readSrc_bp bx₄ (d := saveAt k + 8) (by omega_using [hown, hsv'])) fun s₅ u₅ _ => ?_
  obtain K₅ : Keeps [.esi, .edi] s₃ s₅ := (u₄.keeps.mono (by decide)).widen u₅.keeps
  obtain bx₅ := bx₃.of_keeps K₅ (by decide)
  obtain mem₅ : s₅.mem = s₃.mem := by rw [u₅.mem, u₄.mem]
  refine WP.block_append (WP.mono (csubSel_ok bx₅ (by omega_using [hk0]) hm (po₃.of_keeps K₅ (by decide) (by decide))
    (by rw [K₅.1 _ (by decide)]; exact mk₃) (by rw [mem₅]; exact S₃) (by rw [mem₅, V₃]; exact T₂)
    (by omega_using [htmp]) (by omega_using [hown, htmp]) (by omega_arith)) fun s₆ ⟨O₆, V₆, K₆, _⟩ => ?_)
  obtain bx₆ := bx₅.of_keeps K₆ (by decide)
  obtain sv₆ : ∀ d, saveAt k ≤ d → d + 4 ≤ saveAt k + 16 →
      s₆.mem.readW (off ((arg s 1).setWidth 64) d) 32 = s₁.mem.readW (off ((arg s 1).setWidth 64) d) 32 := fun d h1 h2 => by
    rw [Outside.readW32 O₆ (by omega_arith) (by omega_using [hown, hsv', h2]), mem₅, sv₃ d h1 h2]
  simp only [restoreBP]
  refine wp_movS (readSrc_bp bx₆ (d := saveAt k) (by omega_using [hown, hsv'])) fun s₇ u₇ _ => ?_
  obtain bx₇ := bx₆.of_keeps u₇.keeps (by decide)
  refine wp_movS (readSrc_bp bx₇ (d := saveAt k + 12) (by omega_using [hown, hsv'])) fun s₈ u₈ _ => WP.block_nil ?_
  obtain mem₈ : s₈.mem = s₆.mem := by rw [u₈.mem, u₇.mem]
  obtain W₈ : Outs ((arg s 1).setWidth 64) (outsW k s) s.mem s₈.mem := by
    rw [mem₈]; exact (W₃.trans (by rw [← mem₅]; exact Outs.refl _ _ _)).trans
      (Outside.outs O₆ (oW_mem k s) (by omega_using []) (by omega_using []))
  obtain rv : ∀ {d} {r : Reg}, w32 s₁.mem ((arg s 1).setWidth 64) d = (s.gpr r).toNat →
      s₁.mem.readW (off ((arg s 1).setWidth 64) d) 32 = s.gpr r := fun h => BitVec.eq_of_toNat_eq h
  refine ⟨⟨fun r hr => ?_, ?_⟩, W₈, ?_⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · rw [u₈.other _ (by decide), u₇.gpr, sv₆ _ (Nat.le_refl _) (by omega_using []), rv v₁]
    · rw [u₈.other _ (by decide), u₇.other _ (by decide), K₆.1 _ (by decide), u₅.other _ (by decide), u₄.gpr,
        sv₃ _ (by omega_using []) (by omega_using []), rv v₂]
    · rw [u₈.other _ (by decide), u₇.other _ (by decide), K₆.1 _ (by decide), u₅.gpr, u₄.mem,
        sv₃ _ (by omega_using []) (by omega_using []), rv v₃]
    · rw [u₈.gpr, u₇.mem, sv₆ _ (by omega_using []) (by omega_using []), rv v₄]
    · rw [u₈.other _ (by decide), u₇.other _ (by decide), K₆.1 _ (by decide), K₅.1 _ (by decide),
        K₃.1 _ (by decide), K₁₂.1 _ (by decide)]
  · exact (Outs.frame W₈ hp.outsW_le).readW (r := ⟨(s.gpr .esp).setWidth 64, 4⟩) (Region.contains_self _ 4)
      (fun r hr => by rw [List.mem_singleton.mp hr]; exact hp.ret_ws) (by decide)
  · have hT : val32 s₆.mem ((arg s 1).setWidth 64) (arg s 2).toNat (2 * k) =
        val32 s₂.mem ((arg s 1).setWidth 64) (own k + 4 * (2 * k)) (2 * k + 1) % m := by
      rw [V₆, mem₅, V₃]
    rw [mem₈, hT]
    refine ⟨Nat.mod_lt _ hM.m_pos, ?_⟩
    obtain hA : val32 s₁.mem ((arg s 1).setWidth 64) (arg s 3).toNat (2 * k) = val32 s.mem ((arg s 1).setWidth 64) (arg s 3).toNat (2 * k) :=
      O₁.val32 (by omega_arith) (by omega_using [hown])
    obtain hB' : val32 s₁.mem ((arg s 1).setWidth 64) (arg s 4).toNat (2 * k) = val32 s.mem ((arg s 1).setWidth 64) (arg s 4).toNat (2 * k) :=
      O₁.val32 (by omega_using [this, hsv']) (by omega_using [hown])
    rw [hA, hB'] at hU
    rw [Nat.mod_mul_mod, show 64 * k = 32 * (2 * k) by omega_arith, Nat.mul_comm, hU, Nat.add_mul_mod_self_right]

end


/-! ## The modulus stored, and the call -/

section
variable {k : Nat} {s : State}

/-- The stores of `modStores`, of the words `f j` (`j ∈ L`), through `ecx`, at
`modAt k + 4j` of the working space at `eax`: they write those words, and no
other word of the working space. -/
theorem wordStores_ok (hp : Pre k s) {f : Nat → BitVec 32} :
    ∀ (L : List Nat) (t : State), L.Nodup → (∀ j ∈ L, 4 * j + 4 ≤ 8 * k + 4) → t.gpr .eax = arg s 0 →
      t.wr = s.wr →
      WP isa (.block (L.flatMap fun j => [.mov .ecx (.imm (f j)), .store (at_ .eax (modAt k + 4 * j)) .ecx])) t
        fun u => (∀ j ∈ L, w32 u.mem (wsOf s) (modAt k + 4 * j) = (f j).toNat) ∧
          (∀ d, d + 4 ≤ 4096 → (∀ j ∈ L, d + 4 ≤ modAt k + 4 * j ∨ modAt k + 4 * j + 4 ≤ d) →
            w32 u.mem (wsOf s) d = w32 t.mem (wsOf s) d) ∧
          Outside (wsOf s) (modAt k) (8 * k + 4) t.mem u.mem ∧ Keeps [.ecx] t u
  | [], t, _, _, _, _ => WP.block_nil ⟨fun _ h => (nomatch h), fun _ _ _ => rfl, Outside.refl _ _ _ _,
      Keeps.refl _ _⟩
  | j :: L, t, hnd, hL, heax, hwr => by
    have hn := hp.ws_fit
    have hle := modAt_le hp.k9 hp.k0
    have hj := hL j (List.mem_cons_self ..)
    obtain hws : (wsOf s).toNat = (arg s 0).toNat := by simp only [wsOf, BitVec.toNat_setWidth]; omega_arith
    rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append]
    refine wp_movi fun t₁ u₁ => ?_
    refine wp_storeS (ea_base (by rw [u₁.other _ (by decide)]; exact heax) hn (d := modAt k + 4 * j)
      (by omega_using [hle, hj])) ⟨_, by rw [u₁.wr, hwr, hp.wr]; exact List.mem_singleton_self _,
        Offset.contains_base _ (by omega_using [hle, hj]) (by omega_using [hle, hj, hn, hws])⟩ fun t₂ m₂ => ?_
    have hnd' := (List.nodup_cons.mp hnd)
    have mem₂ : t₂.mem = t.mem.writeW (off (wsOf s) (modAt k + 4 * j)) (f j) := by rw [m₂.mem, u₁.mem, u₁.gpr]
    refine WP.mono (wordStores_ok hp L t₂ hnd'.2 (fun j' h' => hL j' (List.mem_cons_of_mem _ h'))
      (by rw [m₂.gpr, u₁.other _ (by decide)]; exact heax) (by rw [m₂.wr, u₁.wr, hwr]))
      fun u ⟨V, D, O, K⟩ => ⟨fun j' h' => ?_, fun d hd hs' => ?_, ?_, ?_⟩
    · rcases List.mem_cons.mp h' with rfl | h'
      · have hsep : ∀ j'' ∈ L, modAt k + 4 * j' + 4 ≤ modAt k + 4 * j'' ∨
            modAt k + 4 * j'' + 4 ≤ modAt k + 4 * j' := fun j'' h'' => by
          have : j'' ≠ j' := fun e => hnd'.1 (e ▸ h'')
          omega_using [this]
        rw [D _ (by omega_using [hle, hj]) hsep, mem₂, w32_write_self]
      · exact V j' h'
    · rw [D d hd fun j' h' => hs' j' (List.mem_cons_of_mem _ h'), mem₂,
        w32_write_ne (size := 4096) (by omega_using [hn, hws]) (by omega_using [hle, hj]) hd
          (hs' j (List.mem_cons_self ..))]
    · rw [mem₂] at O
      exact ((writeW32_outside _ _ _ (by omega_using [hle, hj])).mono (by omega_using [])
        (by omega_using [hj])).trans O
    · exact (u₁.keeps.trans (m₂.keeps _)).trans K

/-- `modStores`: the modulus's nonzero words and `-m⁻¹ mod 2³²` at `modAt k`. -/
theorem modStores_ok {m : Nat} (hp : Pre k s) (hm0 : mw m 0 ≠ 0) :
    WP isa (.block (modStores k m)) s fun u => ModInB u.mem (wsOf s) k m ∧
      Outside (wsOf s) (modAt k) (8 * k + 4) s.mem u.mem ∧ Keeps [.eax, .ecx] s u ∧ u.gpr .eax = arg s 0 := by
  have hn := hp.ws_fit
  have hle := modAt_le hp.k9 hp.k0
  obtain hws : (wsOf s).toNat = (arg s 0).toNat := by simp only [wsOf, BitVec.toNat_setWidth]; omega_arith
  unfold modStores
  refine wp_movS (hp.readArg rfl rfl (Frame.refl _ _) (i := 0) (by decide)) fun s₁ u₁ _ => ?_
  refine WP.block_append (WP.mono (wordStores_ok hp (f := mw m) _ s₁ ((List.nodup_range).filter _)
    (fun j h => by have := (List.mem_range.mp (List.mem_filter.mp h).1); omega_using [this])
    u₁.gpr u₁.wr) fun s₂ ⟨V₂, _, O₂, K₂⟩ => ?_)
  refine wp_movi fun s₃ u₃ => ?_
  have eax₂ : s₂.gpr .eax = arg s 0 := by rw [K₂.1 _ (by decide), u₁.gpr]
  refine wp_storeS (ea_base (by rw [u₃.other _ (by decide)]; exact eax₂) hn (d := modAt k + 8 * k)
    (by omega_using [hle])) ⟨_, by rw [u₃.wr, K₂.2.2, u₁.wr, hp.wr]; exact List.mem_singleton_self _,
      Offset.contains_base _ (by omega_using [hle]) (by omega_using [hle, hn, hws])⟩ fun s₄ m₄ => WP.block_nil ?_
  have mem₄ : s₄.mem = s₂.mem.writeW (off (wsOf s) (modAt k + 8 * k)) (minv32 (mod k m)) := by
    rw [m₄.mem, u₃.mem, u₃.gpr]
  refine ⟨⟨fun j hj hz => ?_, ?_, hm0, hp.k9, hp.k0⟩, ?_, ?_, ?_⟩
  · rw [mem₄, w32_write_ne (size := 4096) (by omega_using [hn, hws]) (by omega_using [hle])
      (by omega_using [hle, hj]) (by omega_using [hj])]
    exact V₂ j (List.mem_filter.mpr ⟨List.mem_range.mpr hj, by simpa using hz⟩)
  · rw [mem₄, w32_write_self]
  · rw [mem₄, u₁.mem] at *
    exact O₂.trans ((writeW32_outside _ _ _ (by omega_using [hle])).mono (by omega_using []) (by omega_using []))
  · exact (((u₁.keeps.mono (rs' := [.eax, .ecx]) (by decide)).trans (K₂.mono (rs' := [.eax, .ecx]) (by decide))).trans
      (u₃.keeps.mono (rs' := [.eax, .ecx]) (by decide))).trans (m₄.keeps [.eax, .ecx])
  · rw [m₄.gpr, u₃.other _ (by decide), eax₂]

end


/-- Memory outside the ranges `rs` of the working space at `base` and the `d`
bytes of stack below `sp` (the return addresses of a function's own calls). -/
def OutsSp (base : Addr) (rs : List (Nat × Nat)) (sp : BitVec 32) (d : Nat) (m m' : Mem) : Prop :=
  ∀ x, (∀ r ∈ rs, ofs base x < r.1 ∨ r.1 + r.2 ≤ ofs base x) → ¬ (below sp d).Contains x 1 → m' x = m x

/-- No byte is among the 0 bytes below `sp`. -/
theorem not_below_zero (sp : BitVec 32) (x : Addr) : ¬ (below sp 0).Contains x 1 := fun h => by
  simp only [Region.Contains] at h
  omega_arith

/-- The 0 bytes below `sp` are apart from any region. -/
theorem below_zero_disjoint (sp : BitVec 32) (r : Region) : Region.Disjoint (below sp 0) r :=
  fun x h _ => not_below_zero sp x h

theorem OutsSp.outs0 {base : Addr} {rs : List (Nat × Nat)} {sp : BitVec 32} {m m' : Mem}
    (h : OutsSp base rs sp 0 m m') : Outs base rs m m' := fun x hx => h x hx (not_below_zero sp x)

theorem Outs.outsSp {base : Addr} {rs : List (Nat × Nat)} {m m' : Mem} (h : Outs base rs m m') (sp : BitVec 32)
    (d : Nat) : OutsSp base rs sp d m m' := fun x hx _ => h x hx

section
variable {k : Nat} {s : State}

/-- A word of the working space, across a change of memory below `sp` only,
apart from it. -/
theorem w32_below {m m' : Mem} {base : Addr} {sp : BitVec 32} {n : Nat} (hf : Frame [below sp n] m m')
    (hd : Region.Disjoint (below sp n) ⟨base, 8192⟩) (hb : base.toNat + 8192 ≤ 2 ^ 32) {o : Nat}
    (ho : o + 4 ≤ 8192) : w32 m' base o = w32 m base o := by
  simp only [w32]
  rw [hf.readW (r := ⟨base, 8192⟩) (Offset.contains_base _ ho (by omega_using [hb, ho]))
    (fun r hr => by rw [List.mem_singleton.mp hr]; exact fun a h1 h2 => hd a h2 h1) (by decide)]

/-- `vg_<curve>_mul_mod_<p|n>` for a curve that shares its product: the
modulus stored, and the call of `mulCoreFn`, which uses the 4 bytes of stack
below `esp`. -/
theorem mulFnW_ok {c : String} {m : Nat} (hM : MulOk k m) (hp : Pre k s) (hnp : p256Field k m = false)
    (hm0 : mw m 0 ≠ 0) (hns : NoSp (mulCoreFn k m)) (hstk : 4 ≤ (s.gpr .esp).toNat)
    (hsd : Region.Disjoint (below (s.gpr .esp) 4) ⟨wsOf s, 8192⟩)
    (hB : val32 s.mem (wsOf s) (arg s 3).toNat (2 * k) < m) :
    WP isa (mulFnW c k m) s fun u => abiPreserved s u ∧ OutsSp (wsOf s) (outs k s) (s.gpr .esp) 4 s.mem u.mem ∧
      val32 u.mem (wsOf s) (arg s 1).toNat (2 * k) < m ∧
      val32 u.mem (wsOf s) (arg s 1).toNat (2 * k) * 2 ^ (64 * k) % m =
        val32 s.mem (wsOf s) (arg s 2).toNat (2 * k) * val32 s.mem (wsOf s) (arg s 3).toNat (2 * k) % m := by
  have hn := hp.ws_fit
  have hsp := hp.sp_fit
  have hle := modAt_le hp.k9 hp.k0
  have ⟨hsv, hown⟩ := saveAt_le hp.k0 hp.k9
  have := hp.fo; have := hp.fa; have := hp.fb
  obtain hws : (wsOf s).toNat = (arg s 0).toNat := by simp only [wsOf, BitVec.toNat_setWidth]; omega_arith
  unfold mulFnW
  refine WP.seq (WP.mono (modStores_ok hp hm0) fun s₁ ⟨Mo₁, O₁, K₁, _⟩ => ?_)
  obtain esp₁ : s₁.gpr .esp = s.gpr .esp := K₁.1 _ (by decide)
  obtain F₁ : Frame [⟨wsOf s, 8192⟩] s.mem s₁.mem := Outside.frame O₁ (size := 8192) (by omega_using [hle])
  let t₀ := s₁.callEntry.withRegions [⟨argAddr s 0, 16⟩] [⟨wsOf s, 8192⟩]
  obtain mt : t₀.mem = s₁.mem.writeW ((s.gpr .esp - 4).setWidth 64) (s₁.unknowns 0) := by
    show s₁.callEntry.mem = _; rw [State.callEntry_mem, esp₁]
  obtain Ft : Frame [below (s.gpr .esp) 4] s₁.mem t₀.mem := by
    rw [mt]; exact Frame.writeW (Frame.refl _ _) (List.mem_singleton_self _) _
      (below_top (k := 4) (Nat.le_refl _) hstk (by decide))
  obtain espT : t₀.gpr .esp = s.gpr .esp - 4 := by
    show s₁.callEntry.gpr .esp = _; rw [State.callEntry_esp, esp₁]
  -- The callee's arguments are the caller's.
  obtain argT : ∀ i, i < 4 → arg t₀ (i + 1) = arg s i := fun i hi => by
    show arg s₁.callEntry (i + 1) = _
    rw [arg_callEntry (by rw [esp₁]; exact hstk) (by rw [esp₁]; omega_using [hsp, hi]), esp₁]
    have ha : (s.gpr .esp + BitVec.ofNat 32 (4 * (i + 1))).setWidth 64 = argAddr s i := by
      show _ = (s.gpr .esp + BitVec.ofNat 32 (4 + 4 * i)).setWidth 64
      rw [show 4 * (i + 1) = 4 + 4 * i by omega_arith]
    rw [ha]
    exact F₁.readW (hp.arg_contains hi) (fun r hr => by rw [List.mem_singleton.mp hr]; exact hp.args_ws) (by decide)
  obtain a1 : argAddr t₀ 1 = argAddr s 0 := by
    show argAddr s₁.callEntry 1 = _
    rw [argAddr_callEntry, esp₁]; rfl
  obtain ws₀ : (arg t₀ 1).setWidth 64 = wsOf s := by rw [argT 0 (by decide)]
  obtain wT : ∀ o, o + 4 ≤ 8192 → w32 t₀.mem (wsOf s) o = w32 s₁.mem (wsOf s) o := fun o ho =>
    w32_below Ft hsd (by omega_using [hn, hws]) ho
  obtain hpw : PreW k t₀ := by
    refine ⟨by show [_] = [_]; rw [a1], by show [_] = [_]; rw [ws₀], by rw [argT 0 (by decide)]; exact hn,
      by rw [espT, show (4 : BitVec 32) = BitVec.ofNat 32 4 from rfl, sub_toNat hstk]; omega_using [hsp, hstk], by rw [a1, ws₀]; exact hp.args_ws,
      by rw [espT, ws₀]; exact hsd, hp.k0, hp.k9, by rw [argT 1 (by decide)]; exact hp.fo,
      by rw [argT 2 (by decide)]; exact hp.fa, by rw [argT 3 (by decide)]; exact hp.fb⟩
  obtain hMt : ModInB t₀.mem ((arg t₀ 1).setWidth 64) k m := by
    rw [ws₀]
    exact ⟨fun j hj hz => by rw [wT _ (by omega_using [hle, hj])]; exact Mo₁.w j hj hz,
      by rw [wT _ (by omega_using [hle])]; exact Mo₁.inv, hm0, hp.k9, hp.k0⟩
  obtain vT : ∀ o, o + 8 * k ≤ own k →
      val32 t₀.mem (wsOf s) o (2 * k) = val32 s.mem (wsOf s) o (2 * k) := fun o ho => by
    rw [val32_congr (k := 2 * k) fun j hj => wT _ (by omega_using [ho, hj, hown]),
      O₁.val32 (by rw [modAt_eq]; omega_using [ho]) (by omega_using [hn, hws, hown, ho])]
  obtain hBt : val32 t₀.mem ((arg t₀ 1).setWidth 64) (arg t₀ 4).toNat (2 * k) < m := by
    rw [ws₀, argT 3 (by decide), vT _ hp.fb]; exact hB
  let K : Contract isa :=
    { pre := fun u => u = t₀
      post := fun u u' => Outs ((arg u 1).setWidth 64) (outsW k u) u.mem u'.mem ∧
        val32 u'.mem ((arg u 1).setWidth 64) (arg u 2).toNat (2 * k) < m ∧
        val32 u'.mem ((arg u 1).setWidth 64) (arg u 2).toNat (2 * k) * 2 ^ (64 * k) % m =
          val32 u.mem ((arg u 1).setWidth 64) (arg u 3).toNat (2 * k) *
            val32 u.mem ((arg u 1).setWidth 64) (arg u 4).toNat (2 * k) % m
      pub := fun _ _ => True }
  refine WP.call (k := K) (fun u hu => by
      subst hu
      obtain ⟨tr, u', he, A, O, L, C⟩ := mulCoreFn_ok hM hpw hnp hMt hBt
      exact ⟨tr, u', he, A, O, L, C⟩) hns (by rw [esp₁, show stackUse (mulCoreFn k m) = 0 from rfl]; exact hstk)
    (rd := [⟨argAddr s 0, 16⟩]) (wr := [⟨wsOf s, 8192⟩]) rfl ?_ ?_ ?_
  · refine Covers.append_left (Covers.of_mem fun r hr => ?_) (Covers.of_mem fun r hr => ?_)
    · rw [List.mem_singleton.mp hr, K₁.2.1, hp.rd]; exact List.mem_append_left _ (List.mem_singleton_self _)
    · rw [List.mem_singleton.mp hr, K₁.2.2, hp.wr]; exact List.mem_append_right _ (List.mem_singleton_self _)
  · exact Covers.of_mem fun r hr => by rw [List.mem_singleton.mp hr, K₁.2.2, hp.wr]; exact List.mem_singleton_self _
  intro s' rd' wr' cs' F' _ ⟨s₂, m₂, _, O₂, L₂, C₂⟩
  rw [show stackUse (mulCoreFn k m) + 4 = 4 from rfl, esp₁] at F'
  obtain e2 : arg t₀ 2 = arg s 1 := argT 1 (by decide)
  obtain e3 : arg t₀ 3 = arg s 2 := argT 2 (by decide)
  obtain e4 : arg t₀ 4 = arg s 3 := argT 3 (by decide)
  rw [ws₀, e2, m₂] at L₂
  rw [ws₀, e2, e3, e4, m₂] at C₂
  rw [show outsW k t₀ = outs k s by simp only [outsW, outs, e2], ws₀, m₂] at O₂
  -- Memory outside the working space and the call's return address is unchanged.
  obtain hout : ∀ x, ¬ (below (s.gpr .esp) 4).Contains x 1 → (∀ r ∈ outs k s, ofs (wsOf s) x < r.1 ∨
      r.1 + r.2 ≤ ofs (wsOf s) x) → s'.mem x = s.mem x := fun x hx hr => by
    rw [O₂ x hr, Ft x (fun r hr' => by rw [List.mem_singleton.mp hr']; exact hx), O₁ x ?_]
    have hro := hr _ (own_mem k s)
    have hk0 := hp.k0
    rw [modAt_eq]; omega_using [hro, hk0, hown]
  refine ⟨⟨fun r hr => ?_, ?_⟩, fun x hr hx => hout x hx hr, L₂, ?_⟩
  · rw [cs' r hr, K₁.1 r (by simp only [calleeSaved] at hr; revert hr; cases r <;> decide)]
  · rw [Frame.readW F' (r := ⟨(s.gpr .esp).setWidth 64, 4⟩) (Region.contains_self _ 4) (fun r hr => ?_) (by decide),
      Frame.readW F₁ (Region.contains_self _ 4) (fun r hr => by rw [List.mem_singleton.mp hr]; exact hp.ret_ws)
        (by decide)]
    rcases List.mem_append.mp hr with hr | hr
    · rw [List.mem_singleton.mp hr]; exact hp.ret_ws
    · rw [List.mem_singleton.mp hr]
      have hspN := (s.gpr .esp).isLt
      have e1 : ((s.gpr .esp).setWidth 64).toNat = (s.gpr .esp).toNat := by
        rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega_using [hspN])
      have e2 : ((s.gpr .esp - BitVec.ofNat 32 4).setWidth 64).toNat = (s.gpr .esp).toNat - 4 := by
        rw [BitVec.toNat_setWidth, sub_toNat hstk]; exact Nat.mod_eq_of_lt (by omega_using [hspN])
      exact Region.disjoint_of_le (.inr (by dsimp only [below]; rw [e1, e2]; omega_using [hstk]))
        (by dsimp only; rw [e1]; omega_using [hspN]) (by dsimp only [below]; rw [e2]; omega_using [hspN])
  · rw [← vT _ hp.fa, ← vT _ hp.fb]; exact C₂
end


/-! ## Either product -/

/-- What `mulFnW` needs of a modulus whose curve shares its product. -/
theorem sharedCurve_facts {k m : Nat} {c : String} (h : sharedCurve k m = some c) :
    p256Field k m = false ∧ mw m 0 ≠ 0 := by
  unfold sharedCurve at h
  obtain ⟨S, hS, -⟩ := Option.map_eq_some_iff.mp h
  have hp := List.find?_some hS
  have hm := List.mem_of_find?_eq_some hS
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  clear h hS
  revert hm
  revert S
  decide

theorem mulFn_stackUse (k m : Nat) : stackUse (mulFn k m) = if (sharedCurve k m).isSome then 4 else 0 := by
  unfold mulFn
  split <;> rename_i h <;> simp only [h, Option.isSome_some, Option.isSome_none, ite_true, Bool.false_eq_true,
    ite_false]
  · rfl
  · unfold mulFnI mulBody
    split <;> [rfl; (split <;> rfl)]

section
variable {k : Nat} {s : State}

/-- `vg_<curve>_mul_mod_<p|n>`: `[o] = [a] [b] R⁻¹ mod m`, changing memory
outside `[o]` and its own working space only in the stack below `esp` that
it uses. -/
theorem mulFn_ok {m : Nat} (hM : MulOk k m) (hp : Pre k s) (hns : NoSp (mulFn k m))
    (hstk : stackUse (mulFn k m) ≤ (s.gpr .esp).toNat)
    (hsd : Region.Disjoint (below (s.gpr .esp) (stackUse (mulFn k m))) ⟨wsOf s, 8192⟩)
    (hB : val32 s.mem (wsOf s) (arg s 3).toNat (2 * k) < m) :
    WP isa (mulFn k m) s fun u => abiPreserved s u ∧
      OutsSp (wsOf s) (outs k s) (s.gpr .esp) (stackUse (mulFn k m)) s.mem u.mem ∧
      val32 u.mem (wsOf s) (arg s 1).toNat (2 * k) < m ∧
      val32 u.mem (wsOf s) (arg s 1).toNat (2 * k) * 2 ^ (64 * k) % m =
        val32 s.mem (wsOf s) (arg s 2).toNat (2 * k) * val32 s.mem (wsOf s) (arg s 3).toNat (2 * k) % m := by
  rw [mulFn_stackUse] at hstk hsd ⊢
  unfold mulFn at hns ⊢
  split at hns <;> rename_i c h
  · rw [h] at hstk hsd ⊢
    simp only [Option.isSome_some, ite_true] at hstk hsd ⊢
    obtain ⟨hnp, hm0⟩ := sharedCurve_facts h
    exact mulFnW_ok hM hp hnp hm0 (fun i hi => hns i (by simp only [mulFnW, instrs]; exact List.mem_append_right _ hi))
      hstk hsd hB
  · rw [h]
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
    exact WP.mono (mulFnI_ok hM hp hB) fun u ⟨A, O, L, C⟩ => ⟨A, Outs.outsSp O _ _, L, C⟩

end

end

end VG.Proof.Weierstrass.X86.Mont

/-!
# Calls of the Montgomery arithmetic's functions, on x86 (32-bit)

`callOp f body o a b` (`Impl/Weierstrass/X86/Mont.lean`) pushes the working
space at `edi` and the offsets `o`, `a` and `b` as the arguments of the
function `f`, whose code is `body`, and calls it (`callOp_ok`): from a
working space of `8192` bytes (`Scr`, whose `stk` puts the 20 bytes of stack
the call uses apart from it), it changes only `eax`, `ecx` and `edx`, the
number at `o`, the functions' own working space and memory outside the
working space (`CallKeep`: the stack below `esp`), and does what `body`
does. `mulCall_ok`, `addCall_ok` and `subCall_ok` are the calls of `mulFn`,
`addFn` and `subFn` (`MontFn.lean`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86.Mont

open VG VG.X86 VG.X86.Wp VG.Impl.Mont VG.Impl.Mont.X86 VG.Impl.Weierstrass.X86.Mont
open VG.Proof.Mont VG.Proof.Mont.X86

/-- Everything past the working space's 8192 bytes, as offsets from its
base: a call's stack is there. -/
abbrev outW : Nat × Nat := (8192, 2 ^ 64 - 8192)

/-- What a call writing `[o]` may change: `[o]`, the functions' own working
space, and memory outside the working space. -/
abbrev callW (k o : Nat) : List (Nat × Nat) := [(o, 8 * k), (own k, 64 * k), outW]

/-- What a call keeps: the registers but `eax`, `ecx` and `edx`, the regions,
and the memory but `callW`. -/
structure CallKeep (k : Nat) (base : Addr) (o : Nat) (s s' : State) : Prop where
  gpr : ∀ r, r ∉ [Reg.eax, .ecx, .edx] → s'.gpr r = s.gpr r
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  mem : Outs base (callW k o) s.mem s'.mem

variable {s : State} {base : Addr}

/-- The stack a call uses is past the working space. -/
theorem zone_ofs (hs : Scr s base 8192) {x : Addr} (hx : (below (s.gpr .esp) 20).Contains x 1) :
    8192 ≤ ofs base x := by
  obtain ⟨h20, hz⟩ := hs.stk
  have hn := hs.nowrap
  obtain hsp := (s.gpr .esp).isLt
  simp only [Region.Contains] at hx
  simp only [ofs]
  obtain e : ((s.gpr .esp - BitVec.ofNat 32 20).setWidth 64).toNat = (s.gpr .esp).toNat - 20 := by
    rw [BitVec.toNat_setWidth, sub_toNat h20]
    exact Nat.mod_eq_of_lt (by omega_arith)
  generalize ((s.gpr .esp - BitVec.ofNat 32 20).setWidth 64) = z at hx e
  bv_omega

/-- Memory that changed only in the stack a call uses keeps the working space. -/
theorem frame_val32 {dd : Nat} (hs : Scr s base 8192 dd) {m m' : Mem} (hF : Frame [below (s.gpr .esp) 20] m m')
    {d n : Nat} (h : d + 4 * n ≤ 8192) : val32 m' base d n = val32 m base d n := by
  have hn := hs.nowrap
  refine val32_congr fun j hj => congrArg BitVec.toNat (Mem.readW_congr fun i hi => hF _ fun r hr hc => ?_)
  rw [List.mem_singleton.mp hr] at hc
  have := zone_ofs (hs.mono (Nat.zero_le _)) hc
  rw [ofs_off base (by omega_arith)] at this
  omega_arith

/-- The stack a call uses, and its callee's calls, is past the working space. -/
theorem zone_ofsD {D : Nat} (hs : Scr s base 8192 D) {x : Addr} (hx : (below (s.gpr .esp) (20 + D)).Contains x 1) :
    8192 ≤ ofs base x := by
  obtain ⟨h20, hz⟩ := hs.stk
  have hn := hs.nowrap
  obtain hsp := (s.gpr .esp).isLt
  simp only [Region.Contains] at hx
  simp only [ofs]
  obtain e : ((s.gpr .esp - BitVec.ofNat 32 (20 + D)).setWidth 64).toNat = (s.gpr .esp).toNat - (20 + D) := by
    rw [BitVec.toNat_setWidth, sub_toNat h20]
    exact Nat.mod_eq_of_lt (by omega_arith)
  generalize ((s.gpr .esp - BitVec.ofNat 32 (20 + D)).setWidth 64) = z at hx e
  bv_omega

/-- A call of `body`, which from the working space at `edi` and the offsets
`o`, `a` and `b` as its arguments changes only `[o]` and its own working
space, preserves the callee-saved registers, and relates the memory before
and after by `V`, which does not read the call's stack once it returns
(`hV`): its frame of arguments is lost. -/
theorem callOp_ok {f : String} {body : Prog isa} (hsp : NoSp body) {k : Nat}
    (hk0 : 0 < k) (hk9 : k ≤ 9) (hs : Scr s base 8192 (stackUse body)) {o a b : Nat} (ho : o + 8 * k ≤ own k)
    (ha : a + 8 * k ≤ own k) (hb : b + 8 * k ≤ own k) {V : Mem → Mem → Prop}
    (hbody : ∀ t, Pre k t → wsOf t = base → (arg t 1).toNat = o → (arg t 2).toNat = a →
      (arg t 3).toNat = b → Frame [below (s.gpr .esp) 20] s.mem t.mem →
      stackUse body ≤ (t.gpr .esp).toNat → Region.Disjoint (below (t.gpr .esp) (stackUse body)) ⟨base, 8192⟩ →
      WP isa body t fun t' => abiPreserved t t' ∧
        OutsSp base (outs k t) (t.gpr .esp) (stackUse body) t.mem t'.mem ∧ V t.mem t'.mem)
    (hV : ∀ m m₁ m₂, Frame [below (s.gpr .esp) 20] m₁ m₂ → V m m₁ → V m m₂) :
    WP isa (callOp f body o a b) s fun s' => CallKeep k base o s s' ∧
      ∃ m, Frame [below (s.gpr .esp) 20] s.mem m ∧ V m s'.mem := by
  obtain hown := (saveAt_le hk0 hk9).2
  have hn := hs.nowrap
  obtain ⟨h20', hz⟩ := hs.stk
  obtain h20 : 20 ≤ (s.gpr .esp).toNat := by omega_arith
  obtain hspN := (s.gpr .esp).isLt
  rw [callOp]
  refine WP.seq (wp_movS rfl fun s₁ u₁ _ => wp_movS rfl fun s₂ u₂ _ => wp_movS rfl fun s₃ u₃ _ =>
    WP.block_nil ?_)
  obtain g : ∀ r, r ∉ [Reg.eax, .ecx, .edx] → s₃.gpr r = s.gpr r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [u₃.other _ hr.2.2, u₂.other _ hr.2.1, u₁.other _ hr.1]
  obtain m₃ : s₃.mem = s.mem := by rw [u₃.mem, u₂.mem, u₁.mem]
  obtain rd₃ : s₃.rd = s.rd := by rw [u₃.rd, u₂.rd, u₁.rd]
  obtain wr₃ : s₃.wr = s.wr := by rw [u₃.wr, u₂.wr, u₁.wr]
  obtain esp₃ : s₃.gpr .esp = s.gpr .esp := g _ (by decide)
  obtain edi₃ : s₃.gpr .edi = s.gpr .edi := g _ (by decide)
  obtain eax₃ : s₃.gpr .eax = BitVec.ofNat 32 b := by
    rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr]
  obtain ecx₃ : s₃.gpr .ecx = BitVec.ofNat 32 a := by rw [u₃.other _ (by decide), u₂.gpr]
  have edx₃ : s₃.gpr .edx = BitVec.ofNat 32 o := u₃.gpr
  obtain hfit : 4 * [Reg.eax, .ecx, .edx, .edi].length + 4 ≤ (s₃.gpr .esp).toNat := by
    rw [esp₃]; simp only [List.length_cons, List.length_nil]; omega_arith
  obtain hfit' : 4 * [Reg.eax, .ecx, .edx, .edi].length + stackUse body + 4 ≤ (s₃.gpr .esp).toNat := by
    rw [esp₃]; simp only [List.length_cons, List.length_nil]; omega_arith
  -- The callee's view.
  let t := ((pushed [Reg.eax, .ecx, .edx, .edi] s₃).callEntry).withRegions
    [below (s₃.gpr .esp) 16] [⟨base, 8192⟩]
  obtain targ : ∀ i (hi : i < 4), arg t i = s₃.gpr ([Reg.eax, .ecx, .edx, .edi][3 - i]'(by simp; omega_arith)) :=
    fun i hi => callEntry_arg hfit (by decide) (by simpa using hi)
  obtain a0 : arg t 0 = s.gpr .edi := by rw [targ 0 (by decide)]; exact edi₃
  obtain hlt : ∀ x, x < 4096 → (BitVec.ofNat 32 x).toNat = x := fun x hx => by
    rw [BitVec.toNat_ofNat]; omega_arith
  obtain a1 : (arg t 1).toNat = o := by rw [targ 1 (by decide)]; show (s₃.gpr .edx).toNat = o; rw [edx₃, hlt o (by omega_arith)]
  obtain a2 : (arg t 2).toNat = a := by rw [targ 2 (by decide)]; show (s₃.gpr .ecx).toNat = a; rw [ecx₃, hlt a (by omega_arith)]
  obtain a3 : (arg t 3).toNat = b := by rw [targ 3 (by decide)]; show (s₃.gpr .eax).toNat = b; rw [eax₃, hlt b (by omega_arith)]
  obtain hws : wsOf t = base := by show (arg t 0).setWidth 64 = base; rw [a0]; exact hs.edi
  obtain hwsN : (arg t 0).toNat = base.toNat := by rw [a0]; exact hs.edi_toNat
  obtain espT : (t.gpr .esp).toNat = (s.gpr .esp).toNat - 20 := by
    show ((pushed _ s₃).callEntry.gpr .esp).toNat = _
    rw [callEntry_espNat hfit, esp₃]; rfl
  obtain argA : argAddr t 0 = (s₃.gpr .esp - BitVec.ofNat 32 16).setWidth 64 := callEntry_argAddr0 _ _
  obtain argN : (argAddr t 0).toNat = (s.gpr .esp).toNat - 16 := by
    rw [argA, esp₃, BitVec.toNat_setWidth, sub_toNat (by omega_arith)]
    exact Nat.mod_eq_of_lt (by omega_arith)
  obtain retN : ((t.gpr .esp).setWidth 64).toNat = (s.gpr .esp).toNat - 20 := by
    rw [BitVec.toNat_setWidth, espT]; exact Nat.mod_eq_of_lt (by omega_arith)
  obtain fr : Frame [below (s.gpr .esp) 20] s.mem t.mem := by
    have := callEntry_frame hfit (rs := [Reg.eax, .ecx, .edx, .edi]) (by decide)
    rw [m₃, esp₃] at this
    exact this
  obtain hpre : Pre k t := by
    obtain hwsT : (wsOf t).toNat = base.toNat := by rw [hws]
    refine ⟨by show [below (s₃.gpr .esp) 16] = [(⟨argAddr t 0, 16⟩ : Region)]; rw [argA],
      by show [(⟨base, 8192⟩ : Region)] = _; rw [hws], by rw [hwsN]; exact hn, by rw [espT]; omega_arith,
      Region.disjoint_of_le (by simp only; rw [argN, hwsT]; omega_arith) (by simp only; rw [argN]; omega_arith)
        (by simp only; rw [hwsT]; omega_arith),
      Region.disjoint_of_le (by simp only; rw [retN, hwsT]; omega_arith) (by simp only; rw [retN]; omega_arith)
        (by simp only; rw [hwsT]; omega_arith),
      hk0, hk9, by rw [a1]; exact ho, by rw [a2]; exact ha, by rw [a3]; exact hb⟩
  obtain espB : t.gpr .esp = s.gpr .esp - BitVec.ofNat 32 20 := by
    show ((pushed _ s₃).callEntry.gpr .esp) = _
    rw [callEntry_esp', esp₃]; rfl
  obtain hstT : stackUse body ≤ (t.gpr .esp).toNat := by rw [espT]; omega_arith
  obtain hsub : Region.Sub (below (t.gpr .esp) (stackUse body)) (below (s.gpr .esp) (20 + stackUse body)) := by
    rw [espB]; exact below_inner (by omega_arith) h20'
  obtain hdT : Region.Disjoint (below (t.gpr .esp) (stackUse body)) ⟨base, 8192⟩ := fun x h1 h2 => by
    have := zone_ofsD hs (hsub x h1)
    simp only [Region.Contains] at h2
    simp only [ofs] at this
    omega_arith
  let K : Contract isa :=
    { pre := fun u => Pre k u ∧ wsOf u = base ∧ (arg u 1).toNat = o ∧ (arg u 2).toNat = a ∧
        (arg u 3).toNat = b ∧ Frame [below (s.gpr .esp) 20] s.mem u.mem ∧ u = t
      post := fun u u' => OutsSp base (outs k u) (u.gpr .esp) (stackUse body) u.mem u'.mem ∧ V u.mem u'.mem
      pub := fun _ _ => True }
  refine WP.callWith (k := K) (fun u ⟨h1, h2, h3, h4, h5, h6, h7⟩ => by
      subst h7
      obtain ⟨tr, u', he, A, O, W⟩ := hbody _ h1 h2 h3 h4 h5 h6 hstT hdT
      exact ⟨tr, u', he, A, O, W⟩) hsp (by decide) (by decide)
    hfit' (rd := [below (s₃.gpr .esp) 16]) (wr := [⟨base, 8192⟩])
    ⟨⟨hpre, hws, a1, a2, a3, fr, rfl⟩, ?_, ?_⟩ ?_
  · refine Covers.append_left (Covers.of_mem fun r hr => ?_) (Covers.of_mem fun r hr => ?_)
    · rw [List.mem_singleton.mp hr]; simp
    · rw [List.mem_singleton.mp hr, wr₃]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hs.wr)
  · exact Covers.of_mem fun r hr => by rw [List.mem_singleton.mp hr, wr₃]; exact List.mem_cons_of_mem _ hs.wr
  intro s' rd' wr' cs' _ ⟨s₂, m₂, O₂, V₂⟩
  -- The pop loses the arguments' frame, below `esp`.
  obtain fL : Frame [below (s.gpr .esp) 20] s₂.mem s'.mem := by
    rw [esp₃] at m₂; exact Frame.below_mono (wr := []) m₂ (by decide) h20
  refine ⟨⟨fun r hr => ?_, by rw [rd', rd₃], by rw [wr', wr₃], fun x hx => ?_⟩, t.mem, fr, hV _ _ _ fL V₂⟩
  · rw [← g r hr]
    refine cs' r ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h1, h2, h3⟩ := hr
    revert h1 h2 h3; cases r <;> decide
  · by_cases hzx : (below (s.gpr .esp) (20 + stackUse body)).Contains x 1
    · have h1 := zone_ofsD hs hzx
      obtain h2 := hx outW (by simp)
      obtain h3 : ofs base x < 2 ^ 64 := (x - base).isLt
      simp only at h2
      omega_arith
    · obtain hz20 : ¬ (below (s.gpr .esp) 20).Contains x 1 := fun h =>
        hzx (below_sub (sp := s.gpr .esp) (a := 20) (b := 20 + stackUse body) (Nat.le_add_right _ _) h20' x h)
      rw [fL x fun r hr => by rw [List.mem_singleton.mp hr]; exact hz20, O₂ x (fun r hr => ?_)
        (fun h => hzx (hsub x h))]
      · exact fr x fun r hr => by rw [List.mem_singleton.mp hr]; exact hz20
      simp only [outs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [a1]; exact hx _ (List.mem_cons_self ..)
      · exact hx _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))

/-- The bytes of stack below `esp` that a call of `vg_<curve>_mul_mod_<p|n>`
uses beyond the 20 of its arguments and return address: its own call's
return address, for a curve that shares its product (`sharedModuli`,
`mulFnW`). It is read off the curve's name, which the elaborator compares
without evaluating the modulus; `FnOk.dep` checks it is the code's
(`stackUse`). -/
abbrev mulDepth (S : Impl.Weierstrass.Mont.Modulus) : Nat :=
  if sharedModuli.any (·.curve == S.curve) then 4 else 0

/-- What the calls need of a modulus: the product's facts (`MulOk`), at
most nine 64-bit words, code that never writes `esp`, and the stack the
product's call uses (`mulDepth`). -/
structure FnOk (S : Impl.Weierstrass.Mont.Modulus) : Prop where
  mul : MulOk S.k S.m
  k9 : S.k ≤ 9
  nsMul : NoSp (mulFn S.k S.m)
  nsAdd : NoSp (addFn S.k S.m)
  nsSub : NoSp (subFn S.k S.m)
  dep : stackUse (mulFn S.k S.m) = mulDepth S := by rw [mulFn_stackUse]; decide

/-- `mulDepth` is the stack the function's own call uses. -/
theorem stackUse_mulFn {S : Impl.Weierstrass.Mont.Modulus} (hF : FnOk S) : stackUse (mulFn S.k S.m) = mulDepth S :=
  hF.dep

theorem mulDepth_ge (S : Impl.Weierstrass.Mont.Modulus) : 0 ≤ mulDepth S := Nat.zero_le _

/-- `[o] = [a] [b] R⁻¹ mod m` by a call of `vg_<curve>_mul_mod_<p|n>`. -/
theorem mulCall_ok {S : Impl.Weierstrass.Mont.Modulus} (hF : FnOk S) (hs : Scr s base 8192 (mulDepth S)) {o a b : Nat}
    (ho : o + 8 * S.k ≤ own S.k) (ha : a + 8 * S.k ≤ own S.k) (hb : b + 8 * S.k ≤ own S.k)
    (hB : wordsVal s.mem base b S.k < S.m) :
    WP isa (mulCall S o a b) s fun s' => CallKeep S.k base o s s' ∧
      wordsVal s'.mem base o S.k < S.m ∧
      wordsVal s'.mem base o S.k * 2 ^ (64 * S.k) % S.m =
        wordsVal s.mem base a S.k * wordsVal s.mem base b S.k % S.m := by
  obtain hown := (saveAt_le hF.mul.k0 hF.k9).2
  have hs₂₀ := hs.mono (mulDepth_ge S)
  refine WP.mono (callOp_ok hF.nsMul hF.mul.k0 hF.k9 ((stackUse_mulFn hF).symm ▸ hs) ho ha hb
    (V := fun m m' => val32 m' base o (2 * S.k) < S.m ∧
      val32 m' base o (2 * S.k) * 2 ^ (64 * S.k) % S.m =
        val32 m base a (2 * S.k) * val32 m base b (2 * S.k) % S.m)
    (fun t hp hws h1 h2 h3 hfr hst hd => ?_)
    (fun m m₁ m₂ hF h => by rw [frame_val32 hs₂₀ hF (by omega_arith)]; exact h)) fun s' ⟨K, m, hm, V₁, V₂⟩ => ?_
  · refine WP.mono (mulFn_ok hF.mul hp hF.nsMul hst (by rw [hws]; exact hd) (by
      rw [hws, h3, frame_val32 hs₂₀ hfr (by omega_arith), ← wordsVal_eq_val32]; exact hB))
      fun t' ⟨A, O, L, C⟩ => ⟨A, hws ▸ O, ?_⟩
    rw [hws, h1] at L
    rw [hws, h1, h2, h3] at C
    exact ⟨L, C⟩
  · rw [frame_val32 hs₂₀ hm (by omega_arith), frame_val32 hs₂₀ hm (by omega_arith)] at V₂
    refine ⟨K, ?_, ?_⟩
    · rw [wordsVal_eq_val32]; exact V₁
    · rw [wordsVal_eq_val32, wordsVal_eq_val32, wordsVal_eq_val32]; exact V₂

/-- `[o] = [a] + [b] mod m` by a call of `vg_<curve>_add_mod_<p|n>`. -/
theorem addCall_ok {S : Impl.Weierstrass.Mont.Modulus} (hF : FnOk S) (hs : Scr s base 8192) {o a b : Nat}
    (ho : o + 8 * S.k ≤ own S.k) (ha : a + 8 * S.k ≤ own S.k) (hb : b + 8 * S.k ≤ own S.k)
    (hAB : wordsVal s.mem base a S.k + wordsVal s.mem base b S.k < 2 * S.m) :
    WP isa (addCall S o a b) s fun s' => CallKeep S.k base o s s' ∧
      wordsVal s'.mem base o S.k = (wordsVal s.mem base a S.k + wordsVal s.mem base b S.k) % S.m := by
  obtain hown := (saveAt_le hF.mul.k0 hF.k9).2
  refine WP.mono (callOp_ok hF.nsAdd hF.mul.k0 hF.k9 (by rw [show stackUse (addFn S.k S.m) = 0 from rfl]; exact hs) ho ha hb
    (V := fun m m' => val32 m' base o (2 * S.k) = (val32 m base a (2 * S.k) + val32 m base b (2 * S.k)) % S.m)
    (fun t hp hws h1 h2 h3 hfr _ _ => ?_)
    (fun m m₁ m₂ hF h => by rw [frame_val32 hs hF (by omega_arith)]; exact h) (base := base)) fun s' ⟨K, m, hm, V⟩ => ?_
  · refine WP.mono (addFn_ok hF.mul hp (by
      rw [hws, h2, h3, frame_val32 hs hfr (by omega_arith), frame_val32 hs hfr (by omega_arith), ← wordsVal_eq_val32,
        ← wordsVal_eq_val32]; exact hAB))
      fun t' ⟨A, O, L⟩ => ⟨A, hws ▸ Outs.outsSp O _ _, ?_⟩
    rw [hws, h1, h2, h3] at L
    exact L
  · rw [frame_val32 hs hm (by omega_arith), frame_val32 hs hm (by omega_arith)] at V
    refine ⟨K, ?_⟩
    rw [wordsVal_eq_val32, wordsVal_eq_val32, wordsVal_eq_val32]; exact V

/-- `[o] = [a] - [b] mod m` by a call of `vg_<curve>_sub_mod_<p|n>`. -/
theorem subCall_ok {S : Impl.Weierstrass.Mont.Modulus} (hF : FnOk S) (hs : Scr s base 8192) {o a b : Nat}
    (ho : o + 8 * S.k ≤ own S.k) (ha : a + 8 * S.k ≤ own S.k) (hb : b + 8 * S.k ≤ own S.k)
    (hA : wordsVal s.mem base a S.k < S.m) (hB : wordsVal s.mem base b S.k < S.m) :
    WP isa (subCall S o a b) s fun s' => CallKeep S.k base o s s' ∧
      wordsVal s'.mem base o S.k = (wordsVal s.mem base a S.k + S.m - wordsVal s.mem base b S.k) % S.m := by
  obtain hown := (saveAt_le hF.mul.k0 hF.k9).2
  refine WP.mono (callOp_ok hF.nsSub hF.mul.k0 hF.k9 (by rw [show stackUse (subFn S.k S.m) = 0 from rfl]; exact hs) ho ha hb
    (V := fun m m' => val32 m' base o (2 * S.k) =
      (val32 m base a (2 * S.k) + S.m - val32 m base b (2 * S.k)) % S.m)
    (fun t hp hws h1 h2 h3 hfr _ _ => ?_)
    (fun m m₁ m₂ hF h => by rw [frame_val32 hs hF (by omega_arith)]; exact h) (base := base)) fun s' ⟨K, m, hm, V⟩ => ?_
  · refine WP.mono (subFn_ok hF.mul hp
      (by rw [hws, h2, frame_val32 hs hfr (by omega_arith), ← wordsVal_eq_val32]; exact hA)
      (by rw [hws, h3, frame_val32 hs hfr (by omega_arith), ← wordsVal_eq_val32]; exact hB))
      fun t' ⟨A, O, L⟩ => ⟨A, hws ▸ Outs.outsSp O _ _, ?_⟩
    rw [hws, h1, h2, h3] at L
    exact L
  · rw [frame_val32 hs hm (by omega_arith), frame_val32 hs hm (by omega_arith)] at V
    refine ⟨K, ?_⟩
    rw [wordsVal_eq_val32, wordsVal_eq_val32, wordsVal_eq_val32]; exact V

end VG.Proof.Weierstrass.X86.Mont
