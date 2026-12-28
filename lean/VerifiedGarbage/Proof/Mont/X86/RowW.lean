module

public import VerifiedGarbage.Impl.Mont.X86.Dynamic
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.Mont.Words32
public import VerifiedGarbage.Proof.Mont.X86.Words
import VerifiedGarbage.Proof.Mont.X86.Row
import VerifiedGarbage.Proof.Mont.X86.Loop
import VerifiedGarbage.Proof.Mont.X86.WordOps
import VerifiedGarbage.Proof.Mont.X86.Step
import VerifiedGarbage.Proof.Mont.X86.Instr
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.PlainSimp

/-!
# A multiply-accumulate row as a loop (x86, 32-bit)

`mulRowW acc b N` adds `[mult] · [b]` to the window at `[ebx + acc]`, as
`mulRow` does (`mulRow_ok`), in a loop over two words at a time: each word
(`macW_ok`) reads `[ecx + b + d]` and writes `[ebx + acc + d]`, with the
carry word in memory at `[mult + 4]`, and is a step of the row's invariant
(`macW_inv`); then both pointers move up two words (`stepCtl_ok`). `ebx` is
moved back before the carry word is added (`carryUpW_ok`).
-/

@[expose] public section

namespace VG.Proof.Mont.X86

open VG VG.X86 VG.X86.Wp VG.Impl.Mont.X86 VG.Impl.Mont.X86.Dynamic VG.Impl.Mont VG.Proof.Mont

/-- `[r + d]`, with `r` at `4i` bytes into the working space. -/
theorem Scr.ea_regAt {s : State} {base : Addr} {size dd : Nat} (hs : Scr s base size dd) {r : Reg} {i d : Nat}
    (hp : s.gpr r = s.gpr .edi + BitVec.ofNat 32 (4 * i)) (hd : 4 * i + d < size) :
    s.ea (at_ r d) = off base (4 * i + d) := by
  change ((s.gpr r + BitVec.ofNat 32 d).setWidth 64) = _
  rw [hp, Offset.add_add]
  exact hs.ea hd

theorem readSrc_regAt {s : State} {base : Addr} {size : Nat} {dd : Nat} (hs : Scr s base size dd) {r : Reg} {i d : Nat}
    (hp : s.gpr r = s.gpr .edi + BitVec.ofNat 32 (4 * i)) (hd : 4 * i + d + 4 ≤ size) :
    readSrc s (.mem (at_ r d)) = some (s.mem.readW (off base (4 * i + d)) 32) := by
  show s.load32 (s.ea (at_ r d)) = _
  rw [hs.ea_regAt hp (by omega_arith), State.load32, ite_eq_left_iff.mpr fun h => absurd (hs.read hd) h]

/-- A word apart from both ranges that changed. -/
theorem outs2_w32 {base : Addr} {o₁ n₁ o₂ n₂ : Nat} {m m' : Mem}
    (h : Outs base [(o₁, n₁), (o₂, n₂)] m m') {d : Nat} (h₁ : d + 4 ≤ o₁ ∨ o₁ + n₁ ≤ d)
    (h₂ : d + 4 ≤ o₂ ∨ o₂ + n₂ ≤ d) (hd' : d + 4 ≤ 2 ^ 64) :
    w32 m' base d = w32 m base d := by
  have := h.val32 (d := d) (k := 1) (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact h₁
    · exact h₂) hd'
  simpa only [val32, Nat.mul_zero, Nat.add_zero] using this

/-- A number apart from both ranges that changed. -/
theorem outs2_val32 {base : Addr} {o₁ n₁ o₂ n₂ : Nat} {m m' : Mem}
    (h : Outs base [(o₁, n₁), (o₂, n₂)] m m') {d k : Nat} (h₁ : d + 4 * k ≤ o₁ ∨ o₁ + n₁ ≤ d)
    (h₂ : d + 4 * k ≤ o₂ ∨ o₂ + n₂ ≤ d) (hd' : d + 4 * k ≤ 2 ^ 64) :
    val32 m' base d k = val32 m base d k :=
  h.val32 (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact h₁
    · exact h₂) hd'

/-- Two changed ranges, each within a wider one. -/
theorem Outs.cover2 {base : Addr} {o₁ n₁ o₂ n₂ p₁ k₁ p₂ k₂ : Nat} {m m' : Mem}
    (h : Outs base [(o₁, n₁), (o₂, n₂)] m m') (h₁ : p₁ ≤ o₁ ∧ o₁ + n₁ ≤ p₁ + k₁)
    (h₂ : p₂ ≤ o₂ ∧ o₂ + n₂ ≤ p₂ + k₂) : Outs base [(p₁, k₁), (p₂, k₂)] m m' :=
  fun x hx => h x fun r hr => by
    have a := hx _ (List.mem_cons_self ..)
    have b := hx _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp only at a b ⊢ <;> omega

/-- One word of the row: `[ebx + acc + d] += [mult] · [ecx + b + d] + [mult + 4]`,
the carry word to `[mult + 4]`, at the byte `o` of the row. -/
theorem macW_ok {t : State} {base : Addr} {size : Nat} {dd : Nat} (hs : Scr t base size dd) {acc b i j d o w mult : Nat}
    (hecx : t.gpr .ecx = t.gpr .edi + BitVec.ofNat 32 (4 * j))
    (hp : t.gpr .ebx = t.gpr .edi + BitVec.ofNat 32 (4 * (i + j))) (hw : 4 * i + acc = w)
    (ho : 4 * j + d = o) (hb : b + o + 4 ≤ size) (ht : w + o + 4 ≤ size) (hm : mult + 8 ≤ size) :
    WP isa (.block (macW acc b mult d)) t fun u =>
      u.mem = (t.mem.writeW (off base (w + o)) (BitVec.ofNat 32
        (w32 t.mem base mult * w32 t.mem base (b + o) + w32 t.mem base (mult + 4) + w32 t.mem base (w + o)))).writeW
        (off base (mult + 4)) (BitVec.ofNat 32 ((w32 t.mem base mult * w32 t.mem base (b + o) +
          w32 t.mem base (mult + 4) + w32 t.mem base (w + o)) / 2 ^ 32)) ∧
      Keeps [.eax, .edx] t u := by
  have hn := hs.nowrap
  obtain eb : 4 * j + (b + d) = b + o := by omega_arith
  obtain ew : 4 * (i + j) + (acc + d) = w + o := by omega_arith
  simp only [macW]
  refine wp_movS (readSrc_sc hs (d := mult) (by omega_arith)) fun s₀ u₀ _ => ?_
  obtain hs₀ := hs.of_keeps u₀.keeps (by decide)
  obtain hecx₀ : s₀.gpr .ecx = s₀.gpr .edi + BitVec.ofNat 32 (4 * j) := by
    rw [u₀.other _ (by decide), u₀.other _ (by decide)]; exact hecx
  refine wp_movS (readSrc_regAt hs₀ hecx₀ (d := b + d) (by omega_arith)) fun s₁ u₁ _ => ?_
  refine wp_mul fun s₂ m₂ => ?_
  obtain K₂ : Keeps [.eax, .edx] t s₂ := ((u₀.keeps.mono (by decide)).widen u₁.keeps).widen m₂.keeps
  obtain hs₂ := hs.of_keeps K₂ (by decide)
  obtain hp₂ : s₂.gpr .ebx = s₂.gpr .edi + BitVec.ofNat 32 (4 * (i + j)) := by
    rw [K₂.1 _ (by decide), K₂.1 _ (by decide)]; exact hp
  refine wp_addS (readSrc_regAt hs₂ hp₂ (d := acc + d) (by omega_arith)) fun s₃ u₃ c₃ => ?_
  refine wp_adcS rfl c₃ fun s₄ u₄ c₄ => ?_
  obtain K₄ : Keeps [.eax, .edx] t s₄ := (K₂.widen u₃.keeps).widen u₄.keeps
  obtain hs₄ := hs.of_keeps K₄ (by decide)
  refine wp_addS (readSrc_sc hs₄ (d := mult + 4) (by omega_arith)) fun s₅ u₅ c₅ => ?_
  refine wp_adcS rfl c₅ fun s₆ u₆ c₆ => ?_
  obtain K₆ : Keeps [.eax, .edx] t s₆ := (K₄.widen u₅.keeps).widen u₆.keeps
  obtain hs₆ := hs.of_keeps K₆ (by decide)
  obtain hp₆ : s₆.gpr .ebx = s₆.gpr .edi + BitVec.ofNat 32 (4 * (i + j)) := by
    rw [K₆.1 _ (by decide), K₆.1 _ (by decide)]; exact hp
  refine wp_storeS (hs₆.ea_regAt hp₆ (d := acc + d) (by omega_arith))
    (hs₆.write (d := 4 * (i + j) + (acc + d)) (n := 4) (by omega_arith)) fun s₇ m₇ => ?_
  obtain K₇ : Keeps [.eax, .edx] t s₇ := K₆.widen (m₇.keeps [])
  obtain hs₇ := hs.of_keeps K₇ (by decide)
  refine wp_storeS (hs₇.ea (d := mult + 4) (by omega_arith)) (hs₇.write (d := mult + 4) (n := 4) (by omega_arith))
    fun s₈ m₈ => WP.block_nil ?_
  -- The registers and memory along the way.
  obtain m₂' : s₂.mem = t.mem := by rw [m₂.mem, u₁.mem, u₀.mem]
  obtain m₄ : s₄.mem = t.mem := by rw [u₄.mem, u₃.mem, m₂']
  obtain m₆ : s₆.mem = t.mem := by rw [u₆.mem, u₅.mem, m₄]
  obtain eax₁ : s₁.gpr .eax = t.mem.readW (off base mult) 32 := by rw [u₁.other _ (by decide), u₀.gpr]
  have eax₂ := m₂.eax
  have edx₂ := m₂.edx
  rw [eax₁, u₁.gpr, u₀.mem, eb] at eax₂ edx₂
  obtain eax₃ : s₃.gpr .eax = s₂.gpr .eax + t.mem.readW (off base (w + o)) 32 := by
    rw [u₃.gpr, m₂', ew]
  have edx₄ : s₄.gpr .edx = s₃.gpr .edx + 0 + (BitVec.ofBool _).setWidth 32 := u₄.gpr
  obtain eax₄ : s₄.gpr .eax = s₃.gpr .eax := u₄.other _ (by decide)
  obtain edx₃ : s₃.gpr .edx = s₂.gpr .edx := u₃.other _ (by decide)
  obtain eax₅ : s₅.gpr .eax = s₄.gpr .eax + t.mem.readW (off base (mult + 4)) 32 := by
    rw [u₅.gpr, m₄]
  have edx₆ : s₆.gpr .edx = s₅.gpr .edx + 0 + (BitVec.ofBool _).setWidth 32 := u₆.gpr
  obtain eax₆ : s₆.gpr .eax = s₅.gpr .eax := u₆.other _ (by decide)
  obtain edx₅ : s₅.gpr .edx = s₄.gpr .edx := u₅.other _ (by decide)
  obtain hpost := step_regs (t.mem.readW (off base (b + o)) 32) (t.mem.readW (off base mult) 32)
    (t.mem.readW (off base (w + o)) 32) (t.mem.readW (off base (mult + 4)) 32) _ _ rfl rfl
  rw [Nat.mul_comm (t.mem.readW (off base (b + o)) 32).toNat] at hpost
  obtain ex₆ : s₆.gpr .eax = BitVec.ofNat 32 ((t.mem.readW (off base mult) 32).toNat *
      (t.mem.readW (off base (b + o)) 32).toNat) + t.mem.readW (off base (w + o)) 32 +
        t.mem.readW (off base (mult + 4)) 32 := by
    rw [eax₆, eax₅, eax₄, eax₃, eax₂]
  have dx₆ := edx₆
  rw [edx₅, edx₄, edx₃, edx₂, eax₄, eax₃, eax₂, m₂', m₄, ew] at dx₆
  obtain hx : s₆.gpr .eax = BitVec.ofNat 32 (w32 t.mem base mult * w32 t.mem base (b + o) +
      w32 t.mem base (mult + 4) + w32 t.mem base (w + o)) := by
    apply BitVec.eq_of_toNat_eq
    rw [ex₆, hpost.1, BitVec.toNat_ofNat, Nat.add_right_comm]
  obtain hlt := step_lt (t.mem.readW (off base mult) 32).isLt (t.mem.readW (off base (b + o)) 32).isLt
    (t.mem.readW (off base (mult + 4)) 32).isLt (t.mem.readW (off base (w + o)) 32).isLt
  obtain hdx : s₆.gpr .edx = BitVec.ofNat 32 ((w32 t.mem base mult * w32 t.mem base (b + o) +
      w32 t.mem base (mult + 4) + w32 t.mem base (w + o)) / 2 ^ 32) := by
    apply BitVec.eq_of_toNat_eq
    rw [dx₆, hpost.2, BitVec.toNat_ofNat, Nat.add_right_comm, Nat.mod_eq_of_lt (by simp only [w32]; omega_arith)]
  refine ⟨by rw [m₈.mem, m₇.gpr, m₇.mem, m₆, hx, hdx, ew], (K₇.mono (by decide)).widen (m₈.keeps [])⟩

/-- One word of the row, as a step of the row's invariant: the window's low
`j` words and the carry word hold the window's start plus `[mult] · [b]`'s
low `j` words. -/
theorem macW_inv {s t : State} {base : Addr} {size : Nat} {dd : Nat} (hs : Scr t base size dd)
    {acc b i jc d j w N mult : Nat}
    (hecx : t.gpr .ecx = t.gpr .edi + BitVec.ofNat 32 (4 * jc))
    (hp : t.gpr .ebx = t.gpr .edi + BitVec.ofNat 32 (4 * (i + jc))) (hw : 4 * i + acc = w)
    (hd : 4 * jc + d = 4 * j) (hj : j < N) (hb : b + 4 * N ≤ size) (hwN : w + 4 * N + 8 ≤ size)
    (hsep : b + 4 * N ≤ w ∨ w + 4 * N + 8 ≤ b) (hm : mult + 8 ≤ size)
    (hsm : mult + 8 ≤ w ∨ w + 4 * N + 8 ≤ mult) (hbm : b + 4 * N ≤ mult ∨ mult + 8 ≤ b)
    (O : Outs base [(w, 4 * j), (mult + 4, 4)] s.mem t.mem)
    (V : val32 t.mem base w j + 2 ^ (32 * j) * w32 t.mem base (mult + 4) =
      val32 s.mem base w j + w32 s.mem base mult * val32 s.mem base b j) :
    WP isa (.block (macW acc b mult d)) t fun u =>
      Outs base [(w, 4 * (j + 1)), (mult + 4, 4)] s.mem u.mem ∧
      val32 u.mem base w (j + 1) + 2 ^ (32 * (j + 1)) * w32 u.mem base (mult + 4) =
        val32 s.mem base w (j + 1) + w32 s.mem base mult * val32 s.mem base b (j + 1) ∧
      Keeps [.eax, .edx] t u := by
  have hn := hs.nowrap
  refine WP.mono (macW_ok hs hecx hp hw hd (by omega_arith) (by omega_arith) hm) fun u ⟨mu, Ku⟩ => ?_
  obtain mk : w32 t.mem base mult = w32 s.mem base mult :=
    outs2_w32 O (by omega_using [hsm, hj]) (by omega_arith) (by omega_arith)
  obtain bk : w32 t.mem base (b + 4 * j) = w32 s.mem base (b + 4 * j) :=
    outs2_w32 O (by omega_arith) (by omega_using [hbm, hj]) (by omega_arith)
  obtain tk : w32 t.mem base (w + 4 * j) = w32 s.mem base (w + 4 * j) :=
    outs2_w32 O (by omega_arith) (by omega_using [hsm, hj]) (by omega_arith)
  rw [mk, bk, tk] at mu
  generalize hxd : w32 s.mem base mult * w32 s.mem base (b + 4 * j) + w32 t.mem base (mult + 4) +
    w32 s.mem base (w + 4 * j) = x at mu
  obtain hx : x < 2 ^ 64 := hxd ▸ step_lt (s.mem.readW (off base mult) 32).isLt
    (s.mem.readW (off base (b + 4 * j)) 32).isLt (t.mem.readW (off base (mult + 4)) 32).isLt
    (s.mem.readW (off base (w + 4 * j)) 32).isLt
  obtain W₁ := writeW32_outside t.mem base (d := w + 4 * j) (BitVec.ofNat 32 x) (by omega_arith)
  obtain W₂ := writeW32_outside (t.mem.writeW (off base (w + 4 * j)) (BitVec.ofNat 32 x)) base (d := mult + 4)
    (BitVec.ofNat 32 (x / 2 ^ 32)) (by omega_arith)
  rw [← mu] at W₂
  obtain W : Outs base [(w + 4 * j, 4), (mult + 4, 4)] t.mem u.mem :=
    (Outs.of_outside W₁ (by simp)).trans (Outs.of_outside W₂ (by simp))
  refine ⟨(Outs.cover2 O (by omega_arith) (by omega_arith)).trans (Outs.cover2 W (by omega_arith) (by omega_arith)), ?_, Ku⟩
  obtain hlow : val32 u.mem base w j = val32 t.mem base w j :=
    outs2_val32 W (by omega_arith) (by omega_using [hsm, hj]) (by omega_arith)
  obtain htop : w32 u.mem base (w + 4 * j) = x % 2 ^ 32 := by
    rw [mu, w32_write_ne hn (by omega_arith) (by omega_arith) (by omega_using [hsm, hj]), w32_write_self,
      BitVec.toNat_ofNat]
  obtain hcar : w32 u.mem base (mult + 4) = x / 2 ^ 32 := by
    rw [mu, w32_write_self, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_arith)]
  rw [val32_succ, val32_succ, val32_succ, hlow, htop, hcar, pow32_succ]
  obtain hx' := Nat.div_add_mod x (2 ^ 32)
  generalize w32 t.mem base (mult + 4) = c at *
  generalize 2 ^ (32 * j) = P at *
  grind

/-- `ZF` after the loop's comparison: whether `ecx` reached `edi + 4N`. -/
theorem row2_zf (e : BitVec 32) {j N : Nat} (hj : j + 2 ≤ N) (hN : 4 * N < 2 ^ 32) :
    (e + BitVec.ofNat 32 (4 * j) + 8 - (e + BitVec.ofNat 32 (4 * N)) == 0) = decide (j + 2 = N) := by
  by_cases h : j + 2 = N
  · subst h; simp only [decide_true, beq_iff_eq]; bv_omega
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]; bv_omega

theorem row2_ptr (e : BitVec 32) (j : Nat) :
    e + BitVec.ofNat 32 (4 * j) + 8 = e + BitVec.ofNat 32 (4 * (j + 2)) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have : (8 : BitVec 32).toNat = 8 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, this]
  omega_using []

/-- The loop's own instructions, after two words: both pointers move up two
words, and `ZF` says whether the row is done. -/
theorem stepCtl_ok {t : State} {i j N : Nat}
    (hecx : t.gpr .ecx = t.gpr .edi + BitVec.ofNat 32 (4 * j))
    (hp : t.gpr .ebx = t.gpr .edi + BitVec.ofNat 32 (4 * (i + j))) (hj : j + 2 ≤ N) (hN32 : 4 * N < 2 ^ 32) :
    WP isa (.block [.alu .add .ecx (.imm 8), .alu .add .ebx (.imm 8), .mov .eax (.reg .edi),
        .alu .add .eax (.imm (BitVec.ofNat 32 (4 * N))), .alu .cmp .ecx (.reg .eax)]) t fun u =>
      u.mem = t.mem ∧ u.gpr .ecx = u.gpr .edi + BitVec.ofNat 32 (4 * (j + 2)) ∧
      u.gpr .ebx = u.gpr .edi + BitVec.ofNat 32 (4 * (i + (j + 2))) ∧
      u.zf = some (decide (j + 2 = N)) ∧ Keeps [.eax, .ecx, .ebx] t u := by
  refine wp_addS rfl fun s₁ u₁ _ => ?_
  refine wp_addS rfl fun s₂ u₂ _ => ?_
  refine wp_movS rfl fun s₃ u₃ _ => ?_
  refine wp_addS rfl fun s₄ u₄ _ => ?_
  refine wp_cmpS rfl fun s₅ f₅ z₅ => WP.block_nil ?_
  obtain K₅ : Keeps [.eax, .ecx, .ebx] t s₅ :=
    (((((u₁.keeps.mono (rs' := [.eax, .ecx, .ebx]) (by decide)).widen u₂.keeps).widen u₃.keeps).widen
      u₄.keeps).widen (f₅.keeps []))
  obtain edi₅ : s₅.gpr .edi = t.gpr .edi := K₅.1 _ (by decide)
  obtain ecx₄ : s₄.gpr .ecx = t.gpr .edi + BitVec.ofNat 32 (4 * j) + 8 := by
    rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr, hecx]
  obtain ebx₄ : s₄.gpr .ebx = t.gpr .edi + BitVec.ofNat 32 (4 * (i + j)) + 8 := by
    rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide), hp]
  obtain eax₄ : s₄.gpr .eax = t.gpr .edi + BitVec.ofNat 32 (4 * N) := by
    rw [u₄.gpr, u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide)]
  refine ⟨by rw [f₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem], by rw [edi₅, f₅.gpr, ecx₄, row2_ptr],
    by rw [edi₅, f₅.gpr, ebx₄, row2_ptr, Nat.add_assoc], by rw [z₅, ecx₄, eax₄, row2_zf _ hj hN32], K₅⟩

/-- The carry word `[mult + 4]` added to the window's words `N` and `N + 1`,
when the sum fits them. -/
theorem carryUpW_ok {s : State} {base : Addr} {size : Nat} {dd : Nat} (hs : Scr s base size dd) {acc i w N mult : Nat}
    (hp : s.gpr .ebx = s.gpr .edi + BitVec.ofNat 32 (4 * i)) (hw : 4 * i + acc = w)
    (hN : w + 4 * N + 8 ≤ size) (hm : mult + 8 ≤ size)
    (hlt : val32 s.mem base (w + 4 * N) 2 + w32 s.mem base (mult + 4) < 2 ^ 64) :
    WP isa (.block (carryUpW acc N mult)) s fun u =>
      Outside base (w + 4 * N) 8 s.mem u.mem ∧
      val32 u.mem base (w + 4 * N) 2 = val32 s.mem base (w + 4 * N) 2 + w32 s.mem base (mult + 4) ∧
      Keeps [.eax] s u := by
  have hn := hs.nowrap
  obtain e₀ : 4 * i + (acc + 4 * N) = w + 4 * N := by omega_arith
  obtain e₁ : 4 * i + (acc + 4 * N + 4) = w + 4 * N + 4 := by omega_arith
  simp only [carryUpW]
  refine wp_movS (readSrc_regAt hs hp (d := acc + 4 * N) (by omega_arith)) fun s₁ u₁ cf₁ => ?_
  obtain hs₁ := hs.of_keeps u₁.keeps (by decide)
  refine wp_addS (readSrc_sc hs₁ (d := mult + 4) (by omega_arith)) fun s₂ u₂ c₂ => ?_
  obtain k₂ : Keeps [.eax] s s₂ := u₁.keeps.widen u₂.keeps
  obtain hs₂ := hs.of_keeps k₂ (by decide)
  obtain hp₂ : s₂.gpr .ebx = s₂.gpr .edi + BitVec.ofNat 32 (4 * i) := by
    rw [k₂.1 _ (by decide), k₂.1 _ (by decide)]; exact hp
  refine wp_storeS (hs₂.ea_regAt hp₂ (d := acc + 4 * N) (by omega_arith)) (hs₂.write (n := 4) (by omega_arith))
    fun s₃ m₃ => ?_
  obtain k₃ : Keeps [.eax] s s₃ := k₂.widen (m₃.keeps [])
  obtain hs₃ := hs.of_keeps k₃ (by decide)
  obtain hp₃ : s₃.gpr .ebx = s₃.gpr .edi + BitVec.ofNat 32 (4 * i) := by
    rw [k₃.1 _ (by decide), k₃.1 _ (by decide)]; exact hp
  refine wp_movS (readSrc_regAt hs₃ hp₃ (d := acc + 4 * N + 4) (by omega_arith)) fun s₄ u₄ cf₄ => ?_
  refine wp_adcS rfl (by rw [cf₄, m₃.cf]; exact c₂) fun s₅ u₅ _ => ?_
  obtain k₅ : Keeps [.eax] s s₅ := (k₃.widen u₄.keeps).widen u₅.keeps
  obtain hs₅ := hs.of_keeps k₅ (by decide)
  obtain hp₅ : s₅.gpr .ebx = s₅.gpr .edi + BitVec.ofNat 32 (4 * i) := by
    rw [k₅.1 _ (by decide), k₅.1 _ (by decide)]; exact hp
  refine wp_storeS (hs₅.ea_regAt hp₅ (d := acc + 4 * N + 4) (by omega_arith)) (hs₅.write (n := 4) (by omega_arith))
    fun s₆ m₆ => WP.block_nil ?_
  rw [e₀] at m₃
  rw [e₁] at m₆
  obtain hm₂ : s₂.mem = s.mem := by rw [u₂.mem, u₁.mem]
  obtain hm₅ : s₅.mem = s₃.mem := by rw [u₅.mem, u₄.mem]
  rw [hm₂] at m₃
  rw [hm₅, m₃.mem] at m₆
  obtain W₀ := writeW32_outside s.mem base (d := w + 4 * N) (s₂.gpr .eax) (by omega_arith)
  obtain W₁ := writeW32_outside (s.mem.writeW (off base (w + 4 * N)) (s₂.gpr .eax)) base
    (d := w + 4 * N + 4) (s₅.gpr .eax) (by omega_arith)
  rw [← m₆.mem] at W₁
  refine ⟨(W₀.mono (Nat.le_refl _) (by omega_arith)).trans (W₁.mono (by omega_arith) (by omega_arith)), ?_,
    k₅.widen (m₆.keeps [])⟩
  -- The words.
  obtain a₂ : s₂.gpr .eax = s.mem.readW (off base (w + 4 * N)) 32 + s.mem.readW (off base (mult + 4)) 32 := by
    rw [u₂.gpr, u₁.gpr, u₁.mem, e₀]
  have h0 : ∀ x : BitVec 32, x + 0 = x := BitVec.add_zero
  obtain a₅ : s₅.gpr .eax = s₃.mem.readW (off base (w + 4 * N + 4)) 32 +
      (BitVec.ofBool (decide (2 ^ 32 ≤ (s₁.gpr .eax).toNat +
        (s₁.mem.readW (off base (mult + 4)) 32).toNat))).setWidth 32 := by
    rw [u₅.gpr, u₄.gpr, e₁, h0]
  obtain t₁ : w32 s₃.mem base (w + 4 * N + 4) = w32 s.mem base (w + 4 * N + 4) := by
    rw [m₃.mem]; exact w32_write_ne hn (by omega_arith) (by omega_arith) (by omega_arith) _
  rw [u₁.gpr, u₁.mem, e₀, m₃.mem] at a₅
  simp only [val32, Nat.mul_zero, Nat.add_zero]
  rw [m₆.mem, w32_write_ne hn (by omega_arith) (by omega_arith) (by omega_arith), w32_write_self, w32_write_self,
    a₂, a₅, BitVec.toNat_add, BitVec.toNat_add, ofBool_toNat]
  simp only [val32, Nat.mul_zero, Nat.add_zero] at hlt
  rw [m₃.mem] at t₁
  simp only [w32] at t₁ hlt ⊢
  rw [t₁]
  have := (s.mem.readW (off base (w + 4 * N)) 32).isLt
  have := (s.mem.readW (off base (mult + 4)) 32).isLt
  by_cases hc : 2 ^ 32 ≤ (s.mem.readW (off base (w + 4 * N)) 32).toNat + (s.mem.readW (off base (mult + 4)) 32).toNat <;>
    simp only [hc, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false] <;> omega_arith

/-- The window `+= [mult] · [b]` (`N` words), when the sum fits its `N + 2`
words; `ecx` and the carry word `[mult + 4]` are used, and `ebx` restored. -/
theorem mulRowW_ok {s : State} {base : Addr} {size : Nat} {dd : Nat} (hs : Scr s base size dd) {acc b i w N : Nat}
    (hN : 0 < N) (hE : N % 2 = 0) (hp : s.gpr .ebx = s.gpr .edi + BitVec.ofNat 32 (4 * i))
    (hw : 4 * i + acc = w) (hb : b + 4 * N ≤ size) (hwN : w + 4 * N + 8 ≤ size)
    (hsep : b + 4 * N ≤ w ∨ w + 4 * N + 8 ≤ b)
    {mult : Nat} (hm : mult + 8 ≤ size) (hsm : mult + 8 ≤ w ∨ w + 4 * N + 8 ≤ mult)
    (hbm : b + 4 * N ≤ mult ∨ mult + 8 ≤ b)
    (hlt : val32 s.mem base w (N + 2) + w32 s.mem base mult * val32 s.mem base b N < 2 ^ (32 * (N + 2))) :
    WP isa (mulRowW acc b N mult) s fun u =>
      Outs base [(w, 4 * N + 8), (mult + 4, 4)] s.mem u.mem ∧
      val32 u.mem base w (N + 2) = val32 s.mem base w (N + 2) + w32 s.mem base mult * val32 s.mem base b N ∧
      Keeps [.eax, .ecx, .edx] s u := by
  have hn := hs.nowrap
  obtain hN32 : 4 * N < 2 ^ 32 := by have := hs.size_lt; omega_arith
  unfold mulRowW
  refine WP.seq (wp_movS rfl fun s₀ u₀ _ => ?_)
  obtain hs₀ := hs.of_keeps u₀.keeps (by decide)
  refine wp_storeS (hs₀.ea (d := mult + 4) (by omega_arith)) (hs₀.write (d := mult + 4) (n := 4) (by omega_arith))
    fun s₁ m₁ => wp_movS rfl fun s₂ u₂ _ => WP.block_nil ?_
  obtain k₂ : Keeps [.eax, .ecx] s s₂ := ((u₀.keeps.mono (by decide)).widen (m₁.keeps [])).widen u₂.keeps
  obtain mem₂ : s₂.mem = s.mem.writeW (off base (mult + 4)) 0 := by
    rw [u₂.mem, m₁.mem, u₀.gpr, u₀.mem]
  -- The loop: `j` steps done.
  let I : Nat → State → Prop := fun j t =>
    Keeps [.eax, .ebx, .ecx, .edx] s t ∧
    t.gpr .ecx = t.gpr .edi + BitVec.ofNat 32 (4 * j) ∧
    t.gpr .ebx = t.gpr .edi + BitVec.ofNat 32 (4 * (i + j)) ∧
    Outs base [(w, 4 * j), (mult + 4, 4)] s.mem t.mem ∧
    val32 t.mem base w j + 2 ^ (32 * j) * w32 t.mem base (mult + 4) =
      val32 s.mem base w j + w32 s.mem base mult * val32 s.mem base b j
  obtain I₀ : I 0 s₂ := by
    refine ⟨k₂.mono (by decide), ?_, ?_,
      by rw [mem₂]; exact Outs.of_outside (writeW32_outside (d := mult + 4) _ _ _ (by omega_arith)) (by simp), ?_⟩
    · rw [u₂.gpr, u₂.other _ (by decide)]; exact (BitVec.add_zero _).symm
    · rw [k₂.1 _ (by decide), k₂.1 _ (by decide), hp, Nat.add_zero]
    · rw [mem₂, w32_write_self]; simp [val32]
  refine WP.seq (WP.mono (WP.loop (M := isa) (Q := I N)
    (fun m t => ∃ j, m = N - j ∧ j < N ∧ j % 2 = 0 ∧ I j t) ?_ N s₂ ⟨0, by omega_arith, hN, rfl, I₀⟩) ?_)
  · rintro m t ⟨j, rfl, hj, hj2, K, ecx, ebx, O, V⟩
    obtain hj' : j + 2 ≤ N := by omega_arith
    obtain ht := hs.of_keeps K (by decide)
    simp only [mulStepW, List.append_assoc]
    refine WP.block_append (WP.mono (macW_inv ht ecx ebx hw (Nat.add_zero _) hj hb hwN hsep hm hsm hbm O V)
      fun t₁ ⟨O₁, V₁, K₁⟩ => ?_)
    obtain ht₁ := ht.of_keeps K₁ (by decide)
    obtain ecx₁ : t₁.gpr .ecx = t₁.gpr .edi + BitVec.ofNat 32 (4 * j) := by
      rw [K₁.1 _ (by decide), K₁.1 _ (by decide)]; exact ecx
    obtain ebx₁ : t₁.gpr .ebx = t₁.gpr .edi + BitVec.ofNat 32 (4 * (i + j)) := by
      rw [K₁.1 _ (by decide), K₁.1 _ (by decide)]; exact ebx
    refine WP.block_append (WP.mono (macW_inv ht₁ ecx₁ ebx₁ hw (j := j + 1) (by omega_arith) (by omega_arith) hb hwN hsep
      hm hsm hbm O₁ V₁) fun t₂ ⟨O₂, V₂, K₂⟩ => ?_)
    obtain ecx₂ : t₂.gpr .ecx = t₂.gpr .edi + BitVec.ofNat 32 (4 * j) := by
      rw [K₂.1 _ (by decide), K₂.1 _ (by decide)]; exact ecx₁
    obtain ebx₂ : t₂.gpr .ebx = t₂.gpr .edi + BitVec.ofNat 32 (4 * (i + j)) := by
      rw [K₂.1 _ (by decide), K₂.1 _ (by decide)]; exact ebx₁
    refine WP.mono (stepCtl_ok ecx₂ ebx₂ hj' hN32) fun u ⟨mu, su, pu, zu, Ku⟩ => ?_
    obtain I' : I (j + 2) u := by
      refine ⟨K.trans (((K₁.trans K₂).mono (by decide)).widen Ku), su, pu, by rw [mu]; exact O₂, ?_⟩
      rw [mu]; exact V₂
    by_cases hjN : j + 2 = N
    · exact .inl ⟨by simp only [eval, zu, hjN, decide_true, Option.map_some, Bool.not_true], hjN ▸ I'⟩
    · exact .inr ⟨by simp only [eval, zu, decide_eq_false hjN, Option.map_some, Bool.not_false],
        N - (j + 2), by omega_arith, j + 2, rfl, by omega_arith, by omega_arith, I'⟩
  · intro t ⟨K, _, ebx, O, V⟩
    -- `ebx` moves back, and the carry word goes up.
    refine wp_subS rfl fun s₃ u₃ _ => ?_
    obtain K₃ : Keeps [.eax, .ebx, .ecx, .edx] s s₃ := K.widen u₃.keeps
    obtain hs₃ := hs.of_keeps K₃ (by decide)
    obtain hp₃ : s₃.gpr .ebx = s₃.gpr .edi + BitVec.ofNat 32 (4 * i) := by
      rw [u₃.gpr, ebx, u₃.other _ (by decide)]
      refine (BitVec.eq_sub_iff_add_eq.mpr ?_).symm
      rw [BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega_arith
    obtain k₃ : Keeps [.eax, .ecx, .edx] s s₃ :=
      ⟨fun r hr => by
        by_cases hr' : r = .ebx
        · subst hr'; rw [hp₃, hp, K₃.1 _ (by decide)]
        · exact K₃.1 r (by simp_all), K₃.2⟩
    have mem₃ : s₃.mem = t.mem := u₃.mem
    obtain hhi : val32 s₃.mem base (w + 4 * N) 2 = val32 s.mem base (w + 4 * N) 2 := by
      rw [mem₃]; exact outs2_val32 O (by omega_arith) (by omega_using [hsm]) (by omega_arith)
    obtain hsplit : val32 s.mem base w (N + 2) =
        val32 s.mem base w N + 2 ^ (32 * N) * val32 s.mem base (w + 4 * N) 2 := val32_append _ _ _ _ _
    rw [pow32_add, show 32 * 2 = 64 by rfl] at hlt
    obtain hP : 0 < 2 ^ (32 * N) := Nat.two_pow_pos _
    obtain hlt₁ : val32 s₃.mem base (w + 4 * N) 2 + w32 s₃.mem base (mult + 4) < 2 ^ 64 := by
      rw [hhi, mem₃]
      rw [hsplit] at hlt
      refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ (32 * N)) ?_
      rw [Nat.mul_add]
      have := val32_lt t.mem base w N
      omega_arith
    refine WP.mono (carryUpW_ok hs₃ hp₃ hw hwN hm hlt₁) fun u ⟨O₂, V₂, K₄⟩ =>
      ⟨?_, ?_, k₃.trans (K₄.mono (by simp))⟩
    · rw [mem₃] at O₂
      exact (Outs.cover2 O (by omega_arith) (by omega_arith)).trans
        (Outs.of_outside (O₂.mono (o' := w) (n' := 4 * N + 8) (by omega_arith) (by omega_arith)) (by simp))
    · rw [val32_append, V₂, O₂.val32 (d := w) (k := N) (by omega_arith) (by omega_arith), hhi, hsplit, Nat.mul_add, mem₃]
      omega_arith

end VG.Proof.Mont.X86
