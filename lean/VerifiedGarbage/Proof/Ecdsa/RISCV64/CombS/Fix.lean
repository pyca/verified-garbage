module

public import VerifiedGarbage.Impl.Ecdsa.RISCV64.CombSFix
public import VerifiedGarbage.Proof.Ecdsa.RISCV64.CombS.Main
import VerifiedGarbage.Proof.Framework.RISCV64.ByteLoad64
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Mont.WordsCanonical
import VerifiedGarbage.Proof.Ecdh.RISCV64.Bytes

-- separate module: on any layout (`FixLay`), for every curve whose comb's last addition can fail, not only P-224's.

/-!
# The results the comb cannot give, on RISC-V

`CombS.Cfg.fix` after the comb with a short top comb, for a curve whose last
addition fails for `k = e` and `k = n - e` (no other `k < n`: `of_evCheckX`,
`lastSafeX_of_evCheck`, which the kernel checks per curve): the masks of the
scalar being `e` and `n - e` (`eqMask_ok`), then `R = (x : ±y : 1)` by them
(`fix_ok`), on any layout whose slots `FixLay` describes.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.RISCV64.CombS

open VG VG.RISCV64 VG.RISCV64.Steps VG.Impl.Ecdsa.RISCV64 VG.Impl.Weierstrass.RISCV64 VG.Proof.Mont
open VG.Proof.Weierstrass.RISCV64 (maskOf WsReg sel_ok ldAt_ws)
open VG.Proof.X25519.RISCV64 (Rest)
open VG.Proof.Weierstrass
open VG.Impl.Words.RISCV64 (liW li64)

/-! ## The last addition, but for `k = e` and `k = n - e` -/

/-- For each pattern `b` of `L` bits, the `k` in `[0, n)` with `a k ≡ f b`
modulo `n` (`ai` the inverse of `a`) has other low bits in `k + c₀`, or is `e`
or `n - e`. -/
def evCheckX (n c0 L : Nat) (f : Nat → Int) (ai : Int) (e : Nat) : Bool :=
  (List.range (2 ^ L)).all fun b =>
    evBits L (((f b * ai) % (n : Int)).toNat + c0) != b || ((f b * ai) % (n : Int)).toNat == e ||
      ((f b * ai) % (n : Int)).toNat == n - e

/-- Only `k = e` and `k = n - e` below `n` have `n ∣ a k - f b` for `b` the
low bits of `k + c₀`. -/
theorem of_evCheckX {n c0 L e : Nat} {f : Nat → Int} {a ai : Int} (hchk : evCheckX n c0 L f ai e = true)
    (hinv : (n : Int) ∣ a * ai - 1) {k : Nat} (hk : k < n) (hd : (n : Int) ∣ a * k - f (evBits L (k + c0))) :
    k = e ∨ k = n - e := by
  generalize he : evBits L (k + c0) = b at hd
  have hlt : b < 2 ^ L := he ▸ evBits_lt L (k + c0)
  have h1 : (n : Int) ∣ (k : Int) - f b * ai := by
    have e1 : (k : Int) - f b * ai = ai * (a * k - f b) - (a * ai - 1) * k := by grind
    rw [e1]
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_right hd) (Int.dvd_mul_of_dvd_left hinv)
  have h2 : ((k : Int) % n) = (f b * ai) % n := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h1)
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg k) (by omega_using [hk])] at h2
  unfold evCheckX at hchk
  rw [List.all_eq_true] at hchk
  have := hchk b (List.mem_range.mpr hlt)
  rw [← h2, Int.toNat_natCast, he] at this
  simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at this
  exact this

/-- `lastSafe_of_evCheck`, for the scalars but `e` and `n - e`. -/
theorem lastSafeX_of_evCheck {n w J w' e : Nat} (hw : 1 ≤ w) (hJ : 1 ≤ J) (hodd : n % 2 = 1)
    (hnN : n ≤ 2 ^ (2 * (w * J + w')))
    (hchk : evCheckX n ((2 ^ (2 * (w * J + w')) - 1 - n) / 2) w (fun b => 2 * evDig w 0 b) ((n + 1) / 2 : Nat) e = true)
    {k : Nat} (hk : k < n) (he : k ≠ e) (hne : k ≠ n - e) :
    ¬ (n : Int) ∣ (2 * gPart (k + (2 ^ (2 * (w * J + w')) - 1 - n) / 2) (sTs w J w') 1 0 +
      gPart (k + (2 ^ (2 * (w * J + w')) - 1 - n) / 2) (sTs w J w') 0 1 -
      gDig (k + (2 ^ (2 * (w * J + w')) - 1 - n) / 2) 0 w 0) := by
  intro hd
  generalize hX : 2 ^ (2 * (w * J + w')) = X at hnN hchk hd
  generalize hB : k + (X - 1 - n) / 2 = B at hd
  have hBX : B < X := by omega_using [hB, hk, hnN]
  have el := gamb_last (B := B) (ts0 := sTs w J w') (ts1 := sTs w J w') (by rw [sTs_length]; omega_using [])
  rw [sTs_lo (by omega_using [hJ])] at el
  have hXi : (2 : Int) ^ (2 * (w * J + w')) = (X : Int) := by rw [← hX]; push_cast; rfl
  rw [el, gTotal B (.inl rfl), sTs_sum,
    show w * J + w' + (w * J + w') = 2 * (w * J + w') by omega_using [], hX, Nat.mod_eq_of_lt hBX, hXi] at hd
  have hwJ : 1 * 1 ≤ w * J := Nat.mul_le_mul hw hJ
  have hX2 : X % 2 = 0 := by
    rw [← hX, show 2 * (w * J + w') = (2 * (w * J + w') - 1) + 1 by omega_using [hwJ], Nat.pow_succ,
      Nat.mul_mod_left]
  have e0 : 2 * B + 1 + n = 2 * k + X := by omega_using [hB, hk, hnN, hodd, hX2]
  have e1 := congrArg (fun x : Nat => (x : Int)) e0
  push_cast at e1
  have hinv : (n : Int) ∣ 2 * (((n + 1) / 2 : Nat) : Int) - 1 :=
    ⟨1, by have : 2 * ((n + 1) / 2) = n + 1 := by omega_using [hodd]
           have e2 := congrArg (fun x : Nat => (x : Int)) this
           push_cast at e2; omega_using [e2]⟩
  refine (of_evCheckX (a := 2) hchk hinv hk ?_).elim he hne
  rw [hB, ← hDig_evBits (c := 0) (L := w) B (by omega_using []), hDig_g, Nat.zero_mul]
  have e3 : (2 : Int) * k - 2 * gDig B 0 w 0 =
      (2 * (B : Int) + 1 - X - 2 * gDig B 0 w 0) + n := by omega_using [e1]
  rw [e3]
  exact Int.dvd_add hd (Int.dvd_refl _)

/-! ## The masks -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- `liW d tmp v`. -/
theorem wp_liWR {d tmp : Reg} (hdt : d ≠ tmp) (v : BitVec 64)
    (k : ∀ s', s'.gpr d = v → Rest [d, tmp] s s' → s'.mem = s.mem → WP isa (.block is) s' Q) :
    WP isa (.block (liW d tmp v ++ is)) s Q := by
  unfold liW
  split
  · rename_i h
    rw [List.singleton_append]
    refine WP.cons (exec_li h) (k _ ?_ ((Upd.write _ _ _).rest (by simp)) (Upd.write _ _ _).mem)
    rw [(Upd.write _ _ _).gpr, BitVec.ofInt_toInt]
  · refine WP.block_append (WP.mono (ByteLoad.li64_ok hdt v) fun s' h => ?_)
    subst h
    exact k _ (Upd.write _ _ _).gpr (((Upd.write _ _ _).rest (by simp)).trans ((Upd.write _ _ _).rest (by simp)))
      (by rw [(Upd.write _ _ _).mem, (Upd.write _ _ _).mem])

end

/-- Word `j` of the comparison: `t0 |= [o] ^ w`. -/
theorem eqStep_ok {s : State} {base : Addr} (hw : WsReg s base) {o : Nat} (ho : o < 4095) (ho8 : o % 8 = 0)
    (w : BitVec 64) :
    WP isa (.block (ldAt .t1 wb o ++ liW .t2 .t3 w ++ ([.logic .xor .t1 .t1 .t2, .logic .or .t0 .t0 .t1] : List Instr))) s
      fun s' => Rest [.t0, .t1, .t2, .t3] s s' ∧ s'.mem = s.mem ∧
        s'.gpr .t0 = s.gpr .t0 ||| (word s.mem base o ^^^ w) := by
  rw [List.append_assoc]
  refine ldAt_ws hw ho ho8 fun s₁ u₁ => ?_
  refine wp_liWR (by decide) w fun s₂ e₂ r₂ m₂ => ?_
  refine wp_xor fun s₃ u₃ => wp_or fun s₄ u₄ => WP.block_nil ⟨?_, ?_, ?_⟩
  · exact ((u₁.rest (by decide)).trans (r₂.mono (by decide))).trans
      ((u₃.rest (by decide)).trans (u₄.rest (by decide)))
  · rw [u₄.mem, u₃.mem, m₂, u₁.mem]
  · rw [u₄.gpr, u₃.other _ (by decide), u₃.gpr, r₂.gpr _ (by decide), r₂.gpr _ (by decide), e₂, u₁.gpr,
      u₁.other _ (by decide)]

/-- The words of `v` at `o`, word by word. -/
theorem wordsVal_eq_iff_words {m : Mem} {base : Addr} : ∀ (k o v : Nat), v < 2 ^ (64 * k) →
    (wordsVal m base o k = v ↔ ∀ i < k, word m base (o + 8 * i) = BitVec.ofNat 64 (v >>> (64 * i)))
  | 0, o, v, hv => by
    simp only [wordsVal, Nat.mul_zero, Nat.pow_zero] at hv ⊢
    exact ⟨fun _ i hi => absurd hi (Nat.not_lt_zero _), fun _ => by omega_using [hv]⟩
  | k + 1, o, v, hv => by
    rw [wordsVal]
    have ih := wordsVal_eq_iff_words (m := m) (base := base) k (o + 8) (v / 2 ^ 64)
      (by rw [Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_add]; omega_using [hv])
    have hw0 : word m base o = BitVec.ofNat 64 (v >>> (64 * 0)) ↔ (word m base o).toNat = v % 2 ^ 64 := by
      rw [Nat.mul_zero, Nat.shiftRight_zero]
      exact ⟨fun h => by rw [h, BitVec.toNat_ofNat], fun h => BitVec.eq_of_toNat_eq (by rw [h, BitVec.toNat_ofNat])⟩
    have hs : ∀ i, BitVec.ofNat 64 ((v / 2 ^ 64) >>> (64 * i)) = BitVec.ofNat 64 (v >>> (64 * (i + 1))) := fun i => by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add,
        show 64 + 64 * i = 64 * (i + 1) by omega_using []]
    constructor
    · intro h i hi
      have hlo : (word m base o).toNat = v % 2 ^ 64 := by
        have := (word m base o).isLt; omega_using [h, this]
      have hhi : wordsVal m base (o + 8) k = v / 2 ^ 64 := by
        have := (word m base o).isLt; omega_using [h, this]
      rcases i with _ | i
      · exact hw0.mpr hlo
      · rw [show o + 8 * (i + 1) = o + 8 + 8 * i by omega_using [], ← hs i]
        exact (ih.mp hhi) i (by omega_using [hi])
    · intro h
      have hlo := hw0.mp (h 0 (by omega_using []))
      have hhi : wordsVal m base (o + 8) k = v / 2 ^ 64 := ih.mpr fun i hi => by
        rw [hs i, show o + 8 + 8 * i = o + 8 * (i + 1) by omega_using []]
        exact h (i + 1) (by omega_using [hi])
      rw [hlo, hhi]
      omega_using []

/-- The `or` of the `j` first words' `xor`s with `v`'s. -/
theorem eqWords_ok (c : Cfg) {s : State} {base : Addr} (hw : WsReg s base) (v : Nat)
    (hK : c.sl K + 8 * c.n ≤ 4088) (hK8 : c.sl K % 8 = 0) :
    ∀ j ≤ c.n, WP isa (.block ((List.range j).flatMap (fun j =>
      ldAt .t1 wb (c.sl K + 8 * j) ++ Impl.Words.RISCV64.liW .t2 .t3 (BitVec.ofNat 64 (v >>> (64 * j))) ++
        ([.logic .xor .t1 .t1 .t2, .logic .or .t0 .t0 .t1] : List Instr)))) s fun s' =>
      Rest [.t0, .t1, .t2, .t3] s s' ∧ s'.mem = s.mem ∧
      (s'.gpr .t0 = 0#64 ↔ s.gpr .t0 = 0#64 ∧ ∀ i < j, word s.mem base (c.sl K + 8 * i) = BitVec.ofNat 64 (v >>> (64 * i)))
  | 0, _ => WP.block_nil ⟨Rest.refl _ _, rfl, by simp⟩
  | j + 1, hj => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine WP.block_append (WP.mono (eqWords_ok c hw v hK hK8 j (by omega_using [hj])) fun s₁ ⟨r₁, m₁, e₁⟩ => ?_)
    refine WP.mono (eqStep_ok (hw.of_rest r₁) (o := c.sl K + 8 * j) (by omega_using [hK, hj])
      (by omega_using [hK8]) _) fun s₂ ⟨r₂, m₂, e₂⟩ => ⟨r₁.trans r₂, m₂.trans m₁, ?_⟩
    rw [e₂, m₁, BitVec.or_eq_zero_iff, e₁, BitVec.xor_eq_zero_iff]
    constructor
    · intro ⟨⟨h0, hi⟩, hj'⟩
      exact ⟨h0, fun i hi' => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h | h
        · exact hi i h
        · subst h; exact hj'⟩
    · intro ⟨h0, hi⟩
      exact ⟨⟨h0, fun i hi' => hi i (by omega_using [hi'])⟩, hi j (by omega_using [])⟩

/-- `eqMask`: `d` all ones iff the scalar is `v`. -/
theorem eqMask_ok (c : Cfg) {s : State} {base : Addr} (hw : WsReg s base) {v : Nat} (hv : v < 2 ^ (64 * c.n))
    (hK : c.sl K + 8 * c.n ≤ 4088) (hK8 : c.sl K % 8 = 0) {d : Reg} :
    WP isa (.block (Impl.Ecdsa.RISCV64.CombS.Cfg.eqMask c v d)) s fun s' =>
      Rest [.t0, .t1, .t2, .t3, d] s s' ∧ s'.mem = s.mem ∧
      s'.gpr d = maskOf (decide (wordsVal s.mem base (c.sl K) c.n = v)) := by
  unfold Impl.Ecdsa.RISCV64.CombS.Cfg.eqMask
  rw [List.append_assoc, List.singleton_append]
  refine wp_li (imm := 0) (by decide) fun s₁ u₁ => ?_
  refine WP.block_append (WP.mono (eqWords_ok c (hw.of_rest (u₁.rest (ws := [.t0]) (by decide))) v hK hK8 c.n
    (Nat.le_refl _)) fun s₂ ⟨r₂, m₂, e₂⟩ => ?_)
  refine wp_li (imm := 0) (by decide) fun s₃ u₃ => wp_sltu fun s₄ u₄ => wp_subi (imm := 1) (by decide)
    fun s₅ u₅ => WP.block_nil ⟨?_, ?_, ?_⟩
  · exact (((u₁.rest (by simp)).trans (r₂.mono fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with h | h | h | h <;> simp [h])).trans
      ((u₃.rest (by simp)).trans ((u₄.rest (by simp)).trans (u₅.rest (by simp)))))
  · rw [u₅.mem, u₄.mem, u₃.mem, m₂, u₁.mem]
  · have hz : s₂.gpr .t0 = 0#64 ↔ wordsVal s.mem base (c.sl K) c.n = v := by
      rw [e₂, u₁.gpr, u₁.mem, wordsVal_eq_iff_words c.n _ v hv]
      simp
    rw [u₅.gpr, u₄.gpr, u₃.gpr, u₃.other _ (by decide)]
    by_cases h : wordsVal s.mem base (c.sl K) c.n = v
    · have h0 : s₂.gpr .t0 = 0#64 := hz.mpr h
      simp only [h0, BitVec.lt_irrefl, ↓reduceIte, h, decide_true, maskOf]; decide
    · have hne : s₂.gpr .t0 ≠ 0#64 := fun h' => h (hz.mp h')
      have : 0#64 < s₂.gpr .t0 := by
        rw [BitVec.lt_def]; exact Nat.pos_of_ne_zero fun h' => hne (BitVec.eq_of_toNat_eq h')
      simp only [this, ↓reduceIte, h, decide_false, maskOf, Bool.false_eq_true]; decide

/-! ## `R` set for `k = e` and `k = n - e` -/

/-- The slots `fix` uses: `K`, `D`, `R` and `1`, of `c.n` words, aligned,
within reach of `ld`'s offsets; `D`'s and `R`'s apart, and `1`'s apart from
`R`'s. -/
structure FixLay (c : Cfg) : Prop where
  K : c.sl K + 8 * c.n ≤ 4088 ∧ c.sl K % 8 = 0
  al : ∀ x ∈ [c.sl DX, c.sl DY, c.sl DZ, c.sl RX, c.sl RY, c.sl RZ, c.sl ONEP], x % 8 = 0 ∧ x + 8 * c.n ≤ 4096
  dy : c.sl DY + 8 * c.n ≤ c.sl DZ ∧ c.sl DX + 8 * c.n ≤ c.sl DY
  rd : c.sl RZ + 8 * c.n ≤ c.sl DX ∧ c.sl RY + 8 * c.n ≤ c.sl RZ ∧ c.sl RX + 8 * c.n ≤ c.sl RY
  one : c.sl ONEP + 8 * c.n ≤ c.sl RX

/-- What `fix` writes: `R`'s and `D`'s slots. -/
def fixW (c : Cfg) : List (Nat × Nat) :=
  [(c.sl RX, 8 * c.n), (c.sl RY, 8 * c.n), (c.sl RZ, 8 * c.n), (c.sl DX, 8 * c.n), (c.sl DY, 8 * c.n),
    (c.sl DZ, 8 * c.n)]

/-- `fix`: `R` unchanged for a scalar `k` but `e` and `n - e`, `(x : y : 1)`
for `e` and `(x : -y : 1)` for `n - e`, in Montgomery's form. -/
theorem fix_ok (c : Cfg) (hl : FixLay c) {s : State} {base : Addr} (hw : WsReg s base) {e x y : Nat}
    (he : e < 2 ^ (64 * c.n)) (hne : c.C.n - e < 2 ^ (64 * c.n)) (hd : e ≠ c.C.n - e) :
    WP isa (.block (Impl.Ecdsa.RISCV64.CombS.Cfg.fix c e x y)) s fun s' =>
      Rest [.t0, .t1, .t2, .t3, .a5, .a6, .a7] s s' ∧ Unch base (fixW c) s.mem s'.mem ∧
      (wordsVal s.mem base (c.sl K) c.n ≠ e → wordsVal s.mem base (c.sl K) c.n ≠ c.C.n - e →
        ∀ o ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s'.mem base o c.n = wordsVal s.mem base o c.n) ∧
      ((wordsVal s.mem base (c.sl K) c.n = e ∨ wordsVal s.mem base (c.sl K) c.n = c.C.n - e) →
        wordsVal s'.mem base (c.sl RX) c.n = Impl.Ecdsa.RISCV64.CombS.Cfg.montF c x % 2 ^ (64 * c.n) ∧
        wordsVal s'.mem base (c.sl RZ) c.n = wordsVal s.mem base (c.sl ONEP) c.n) ∧
      (wordsVal s.mem base (c.sl K) c.n = e →
        wordsVal s'.mem base (c.sl RY) c.n = Impl.Ecdsa.RISCV64.CombS.Cfg.montF c y % 2 ^ (64 * c.n)) ∧
      (wordsVal s.mem base (c.sl K) c.n = c.C.n - e →
        wordsVal s'.mem base (c.sl RY) c.n = Impl.Ecdsa.RISCV64.CombS.Cfg.montF c (c.C.p - y) % 2 ^ (64 * c.n)) := by
  obtain ⟨⟨hK, hK8⟩, hal, ⟨hdy, hdx⟩, ⟨hrz, hry, hrx⟩, hone⟩ := hl
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hal
  obtain ⟨⟨aDX, bDX⟩, ⟨aDY, bDY⟩, ⟨aDZ, bDZ⟩, ⟨aRX, bRX⟩, ⟨aRY, bRY⟩, ⟨aRZ, bRZ⟩, ⟨aO, bO⟩⟩ := hal
  generalize hk : wordsVal s.mem base (c.sl K) c.n = k
  unfold Impl.Ecdsa.RISCV64.CombS.Cfg.fix
  simp only [List.append_assoc]
  refine WP.block_append (WP.mono (eqMask_ok c hw he hK hK8 (d := .a5)) fun s₁ ⟨r₁, m₁, e₁⟩ => ?_)
  obtain hw₁ := hw.of_rest r₁
  refine WP.block_append (WP.mono (eqMask_ok c hw₁ hne hK hK8 (d := .a6)) fun s₂ ⟨r₂, m₂, e₂⟩ => ?_)
  obtain hw₂ := hw₁.of_rest r₂
  rw [m₁, hk] at e₂
  rw [hk] at e₁
  obtain a5₂ : s₂.gpr .a5 = maskOf (decide (k = e)) := by rw [r₂.gpr _ (by decide), e₁]
  refine WP.block_append (WP.mono (VG.Proof.Weierstrass.RISCV64.setConst_ok c.n hw₂ aDX (by omega_using [bDX]))
    fun s₃ ⟨r₃, O₃, v₃⟩ => ?_)
  obtain hw₃ := hw₂.of_rest r₃
  refine WP.block_append (WP.mono (VG.Proof.Weierstrass.RISCV64.setConst_ok c.n hw₃ aDY (by omega_using [bDY]))
    fun s₄ ⟨r₄, O₄, v₄⟩ => ?_)
  obtain hw₄ := hw₃.of_rest r₄
  refine WP.block_append (WP.mono (VG.Proof.Weierstrass.RISCV64.setConst_ok c.n hw₄ aDZ (by omega_using [bDZ]))
    fun s₅ ⟨r₅, O₅, v₅⟩ => ?_)
  obtain hw₅ := hw₄.of_rest r₅
  rw [List.singleton_append]
  refine wp_mv fun s₆ u₆ => ?_
  obtain hw₆ := hw₅.of_rest (u₆.rest (ws := [.a7]) (by decide))
  obtain a7₆ : s₆.gpr .a7 = if decide (k = c.C.n - e) then BitVec.allOnes 64 else 0 := by
    rw [u₆.gpr, r₅.gpr _ (by decide), r₄.gpr _ (by decide), r₃.gpr _ (by decide), e₂]
  refine WP.block_append (WP.mono (sel_ok (decide (k = c.C.n - e)) c.n hw₆ a7₆ aDY aDY aDZ
    (by omega_using [bDY]) (by omega_using [bDY]) (by omega_using [bDZ]) (.inl (Nat.le_refl _)) (.inl (by omega_using [hdy])))
    fun s₇ ⟨v₇, r₇, O₇⟩ => ?_)
  obtain hw₇ := hw₆.of_rest r₇
  rw [List.singleton_append]
  refine wp_or fun s₈ u₈ => ?_
  obtain hw₈ := hw₇.of_rest (u₈.rest (ws := [.a7]) (by decide))
  obtain a7₈ : s₈.gpr .a7 = if decide (k = e ∨ k = c.C.n - e) then BitVec.allOnes 64 else 0 := by
    have g : ∀ r ∈ [Reg.a5, Reg.a6], s₇.gpr r = s₂.gpr r := fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;>
        rw [r₇.gpr _ (by decide), u₆.other _ (by decide), r₅.gpr _ (by decide), r₄.gpr _ (by decide),
          r₃.gpr _ (by decide)]
    rw [u₈.gpr, g _ (by simp), g _ (by simp), a5₂, e₂]
    by_cases h1 : k = e
    · rw [decide_eq_true h1, decide_eq_true (Or.inl h1)]; simp only [maskOf, ↓reduceIte]; split <;> decide
    · by_cases h2 : k = c.C.n - e
      · rw [decide_eq_false h1, decide_eq_true h2, decide_eq_true (Or.inr h2)]; simp [maskOf]
      · rw [decide_eq_false h1, decide_eq_false h2, decide_eq_false (by omega_using [h1, h2])]; simp [maskOf]
  refine WP.block_append (WP.mono (sel_ok (decide (k = e ∨ k = c.C.n - e)) c.n hw₈ a7₈ aRX aRX aDX (by omega_using [bRX]) (by omega_using [bRX])
    (by omega_using [bDX]) (.inl (Nat.le_refl _)) (.inl (by omega_using [hrz, hry, hrx, bRX])))
    fun s₉ ⟨v₉, r₉, O₉⟩ => ?_)
  obtain hw₉ := hw₈.of_rest r₉
  refine WP.block_append (WP.mono (sel_ok (decide (k = e ∨ k = c.C.n - e)) c.n hw₉ (by rw [r₉.gpr _ (by decide)]; exact a7₈) aRY aRY aDY
    (by omega_using [bRY]) (by omega_using [bRY]) (by omega_using [bDY]) (.inl (Nat.le_refl _))
    (.inl (by omega_using [hrz, hry, hdx])))
    fun s₁₀ ⟨v₁₀, r₁₀, O₁₀⟩ => ?_)
  obtain hw₁₀ := hw₉.of_rest r₁₀
  refine WP.mono (sel_ok (decide (k = e ∨ k = c.C.n - e)) c.n hw₁₀ (by rw [r₁₀.gpr _ (by decide), r₉.gpr _ (by decide)]; exact a7₈) aRZ aRZ aO
    (by omega_using [bRZ]) (by omega_using [bRZ]) (by omega_using [bO]) (.inl (Nat.le_refl _))
    (.inr (by omega_using [hone, hrx, hry])))
    fun s₁₁ ⟨v₁₁, r₁₁, O₁₁⟩ => ?_
  -- What is kept.
  obtain m₆ : s₆.mem = s₅.mem := u₆.mem
  obtain m₈ : s₈.mem = s₇.mem := u₈.mem
  obtain m₂ : s₂.mem = s.mem := m₂.trans m₁
  obtain U : Unch base (fixW c) s.mem s₁₁.mem := by
    rw [← m₂]
    refine ((((((((O₃.unch.trans O₄.unch).trans O₅.unch).trans (m₆ ▸ O₇.unch)).trans (m₈ ▸ O₉.unch)).trans
      O₁₀.unch).trans O₁₁.unch)).cover ?_)
    intro w hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hw
    refine ⟨w, ?_, Nat.le_refl _, Nat.le_refl _⟩
    simp only [fixW, List.mem_cons, List.not_mem_nil, or_false]
    rcases hw with h | h | h | h | h | h | h <;> subst h <;> simp
  refine ⟨?_, U, ?_, ?_, ?_, ?_⟩
  · exact (r₁.mono (by decide)).trans ((r₂.mono (by decide)).trans ((r₃.mono (by decide)).trans
      ((r₄.mono (by decide)).trans ((r₅.mono (by decide)).trans ((u₆.rest (by decide)).trans
      ((r₇.mono (by decide)).trans ((u₈.rest (by decide)).trans ((r₉.mono (by decide)).trans
      ((r₁₀.mono (by decide)).trans (r₁₁.mono (by decide)))))))))))
  -- The values, slot by slot.
  all_goals
    have hn := hw.nowrap
    have eD : ∀ d, d + 8 * c.n ≤ 4096 → (d + 8 * c.n ≤ c.sl DX ∨ c.sl DZ + 8 * c.n ≤ d) →
        wordsVal s₅.mem base d c.n = wordsVal s.mem base d c.n := fun d hd h => by
      rw [O₅.wordsVal (by omega_using [h, hdx, hdy]) (by omega_using [hd]),
        O₄.wordsVal (by omega_using [h, hdx, hdy]) (by omega_using [hd]),
        O₃.wordsVal (by omega_using [h, hdx, hdy]) (by omega_using [hd]), m₂]
    have eR : ∀ d, d + 8 * c.n ≤ 4096 → (d + 8 * c.n ≤ c.sl RX ∨ c.sl RX + 8 * c.n ≤ d) →
        (d + 8 * c.n ≤ c.sl DX ∨ c.sl DZ + 8 * c.n ≤ d) →
        wordsVal s₉.mem base d c.n = wordsVal s.mem base d c.n := fun d hd h h' => by
      rw [O₉.wordsVal h (by omega_using [hd]), m₈,
        O₇.wordsVal (by omega_using [h', hdx, hdy]) (by omega_using [hd]), m₆, eD d hd h']
    have x₉ : wordsVal s₉.mem base (c.sl RX) c.n = if decide (k = e ∨ k = c.C.n - e) then
        Impl.Ecdsa.RISCV64.CombS.Cfg.montF c x % 2 ^ (64 * c.n) else wordsVal s.mem base (c.sl RX) c.n := by
      rw [v₉, m₈, O₇.wordsVal (by omega_using [hdx]) (by omega_using [bDX]), m₆,
        O₅.wordsVal (by omega_using [hdx, hdy]) (by omega_using [bDX]), O₄.wordsVal (by omega_using [hdx]) (by omega_using [bDX]), v₃,
        O₇.wordsVal (by omega_using [hrx, hry, hrz, hdx]) (by omega_using [bRX]), m₆,
        eD _ bRX (by omega_using [hrx, hry, hrz])]
    have x₁₁ : wordsVal s₁₁.mem base (c.sl RX) c.n = wordsVal s₉.mem base (c.sl RX) c.n := by
      rw [O₁₁.wordsVal (by omega_using [hrx, hry]) (by omega_using [bRX]),
        O₁₀.wordsVal (by omega_using [hrx]) (by omega_using [bRX])]
    have y₉ : wordsVal s₉.mem base (c.sl DY) c.n = if decide (k = c.C.n - e) then
        Impl.Ecdsa.RISCV64.CombS.Cfg.montF c (c.C.p - y) % 2 ^ (64 * c.n) else
        Impl.Ecdsa.RISCV64.CombS.Cfg.montF c y % 2 ^ (64 * c.n) := by
      rw [O₉.wordsVal (by omega_using [hrx, hry, hrz, hdx]) (by omega_using [bDY]), m₈, v₇, m₆, v₅,
        O₅.wordsVal (by omega_using [hdy]) (by omega_using [bDY]), v₄]
    have y₁₁ : wordsVal s₁₁.mem base (c.sl RY) c.n = if decide (k = e ∨ k = c.C.n - e) then
        wordsVal s₉.mem base (c.sl DY) c.n else wordsVal s.mem base (c.sl RY) c.n := by
      rw [O₁₁.wordsVal (by omega_using [hry]) (by omega_using [bRY]), v₁₀,
        eR _ bRY (by omega_using [hrx]) (by omega_using [hry, hrz])]
    have z₁₁ : wordsVal s₁₁.mem base (c.sl RZ) c.n = if decide (k = e ∨ k = c.C.n - e) then
        wordsVal s.mem base (c.sl ONEP) c.n else wordsVal s.mem base (c.sl RZ) c.n := by
      rw [v₁₁, O₁₀.wordsVal (by omega_using [hone, hrx]) (by omega_using [bO]),
        O₁₀.wordsVal (by omega_using [hry]) (by omega_using [bRZ]),
        eR _ bO (by omega_using [hone]) (by omega_using [hone, hrx, hry, hrz]),
        eR _ bRZ (by omega_using [hrx, hry]) (by omega_using [hrz])]
  · intro h1 h2 o ho
    have hf : decide (k = e ∨ k = c.C.n - e) = false := decide_eq_false (by omega_using [h1, h2])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · rw [x₁₁, x₉, hf]; rfl
    · rw [y₁₁, hf]; rfl
    · rw [z₁₁, hf]; rfl
  · intro h
    have ht : decide (k = e ∨ k = c.C.n - e) = true := decide_eq_true h
    rw [x₁₁, x₉, z₁₁, ht]
    exact ⟨rfl, rfl⟩
  · intro h
    have ht : decide (k = e ∨ k = c.C.n - e) = true := decide_eq_true (.inl h)
    have hf : decide (k = c.C.n - e) = false := decide_eq_false fun h' => hd (h ▸ h')
    rw [y₁₁, ht, y₉, hf]; rfl
  · intro h
    have ht : decide (k = e ∨ k = c.C.n - e) = true := decide_eq_true (.inr h)
    have ht' : decide (k = c.C.n - e) = true := decide_eq_true h
    rw [y₁₁, ht, y₉, ht']; rfl

end VG.Proof.Ecdsa.RISCV64.CombS
