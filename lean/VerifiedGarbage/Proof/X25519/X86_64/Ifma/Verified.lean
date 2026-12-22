module

public import VerifiedGarbage.Impl.X25519.X86_64.Ifma
public import VerifiedGarbage.Proof.X25519.Contract
public import VerifiedGarbage.Proof.X25519.X86_64.Ifma.Part1
public import VerifiedGarbage.Proof.X25519.X86_64.Iter
public import VerifiedGarbage.Proof.X25519.X86_64.Main
import VerifiedGarbage.Proof.Framework.X86_64.TaintPtr
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintPtr
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Framework.TacticTemplate
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.Mxcsr
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.X25519.X86_64.Adx.A24
import VerifiedGarbage.Proof.X25519.X86_64.Adx.Lit
import VerifiedGarbage.Proof.X25519.X86_64.Env
import VerifiedGarbage.Proof.X25519.X86_64.Ifma.Lit
import VerifiedGarbage.Proof.X25519.X86_64.Ifma.Setup
import VerifiedGarbage.Proof.X25519.X86_64.Verified
meta import VerifiedGarbage.Impl.X25519.X86_64.Ifma
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.TacticTemplate
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
meta import VerifiedGarbage.Proof.Framework.X86_64.Mxcsr
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.X25519.Contract
meta import VerifiedGarbage.Proof.X25519.X86_64.Adx.A24
meta import VerifiedGarbage.Proof.X25519.X86_64.Adx.Lit
meta import VerifiedGarbage.Proof.X25519.X86_64.Ifma.Lit
meta import VerifiedGarbage.Proof.X25519.X86_64.Main
meta import VerifiedGarbage.Proof.X25519.X86_64.Verified

/-!
# X25519 on x86-64 with AVX512_IFMA: stages 2 and 3 of an iteration

From `(BB, AA, CB, DA)` in the lanes of `ymm0–ymm4`, stage 2 and its product
leave `(BB, AA + a24 E, x₃', t)` there, and its first operand, with `AA` and
`E`, in `ymm10–ymm14`; stage 3 and its product then leave
`(x₂', z₂', x₃', z₃')`.
-/

@[expose] public section

namespace VG.Proof.X25519.X86_64.Ifma

open VG VG.X86_64 VG.Impl.X25519.X86_64 VG.Impl.X25519.X86_64.Ifma VG.Proof.X25519 VG.Spec.X25519
open VG.Proof.X25519.X86_64 (Scr Outside Outside.mono)
open VG.Proof.Poly1305.X86_64.Avx2 (xr qw)

theorem fe5_zero : fe5 (fun _ => 0) = 0 := rfl

/-- Stage 2 and its product. -/
theorem part2_ok {s : State} {base : Addr} {x1 : Nat → Nat} (hs : Scr s base) (hk : Consts s.mem base x1)
    (hy : ∀ l < 4, ∀ i < 5, lanes s 0 l i < 2 ^ 61) :
    WP isa (.block (stage2 ++ mulG true)) s fun s' => Kept base s s' ∧
      (∀ l < 4, ∀ i < 5, lanes s' 0 l i < 2 ^ 62 ∧ lanes s' 10 l i < 2 ^ 52) ∧
      fe5 (lanes s' 10 0) = fe5 (lanes s 0 1) ∧
      fe5 (lanes s' 10 1) = fe5 (lanes s 0 1) - fe5 (lanes s 0 0) ∧
      fe5 (lanes s' 0 0) = fe5 (lanes s 0 0) ∧
      fe5 (lanes s' 0 1) = fe5 (lanes s 0 1) + (fe5 (lanes s 0 1) - fe5 (lanes s 0 0)) * Spec.X25519.a24 ∧
      fe5 (lanes s' 0 2) = (fe5 (lanes s 0 3) + fe5 (lanes s 0 2)) * (fe5 (lanes s 0 3) + fe5 (lanes s 0 2)) ∧
      fe5 (lanes s' 0 3) = (fe5 (lanes s 0 3) - fe5 (lanes s 0 2)) * (fe5 (lanes s 0 3) - fe5 (lanes s 0 2)) := by
  have hr := hs.rdi
  simp only [stage2, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (s2a_wp hr (scr_ctx hs) hk.c hy) fun s₁ ⟨v₁, m₁, u₁, k₁⟩ => ?_
  obtain hs₁ := scr_of hs (vm_gpr v₁) (vm_wr v₁)
  obtain hk₁ : Consts s₁.mem base x1 := by rw [m₁]; exact hk
  rw [WP.block_append_iff]
  refine WP.mono (carryU_wp hs₁.rdi (scr_ctx hs₁) hk₁.c fun l hl i hi => (u₁ l hl i hi).2)
    fun s₂ ⟨v₂, m₂, u₂, k₂⟩ => ?_
  obtain hs₂ := scr_of hs₁ (vm_gpr v₂) (vm_wr v₂)
  obtain hk₂ : Consts s₂.mem base x1 := by rw [m₂]; exact hk₁
  rw [WP.block_append_iff]
  refine WP.mono (s2b_wp hs₂.rdi (scr_ctx hs₂) hk₂) fun s₃ ⟨v₃, m₃, u₃, k₃⟩ => ?_
  obtain hs₃ := scr_of hs₂ (vm_gpr v₃) (vm_wr v₃)
  obtain e0 : ∀ l < 4, ∀ i < 5, lanes s₃ 0 l i = lanes s 0 l i := fun l hl i hi => by
    rw [lanes_keep (s := s₂) (s' := s₃) (r0 := 0) (fun r hr _ h2 l hl => k₃ r hr (.inl (by omega_using [h2])) l hl)
        (by decide) l hl i hi,
      lanes_keep (s := s₁) (s' := s₂) (r0 := 0) (fun r _ _ h2 l hl => k₂ r (by omega_using [h2]) l hl) (by decide) l hl i hi,
      lanes_keep (s := s) (s' := s₁) (r0 := 0) (fun r _ _ h2 l hl => k₁ r (by omega_using [h2]) l hl) (by decide) l hl i hi]
  obtain e10 := lanes_keep (s := s₂) (s' := s₃) (r0 := 10) (fun r hr h1 _ l hl => k₃ r hr (.inr h1) l hl) (by decide)
  obtain bU : ∀ l < 4, ∀ i < 5, lanes s₃ 10 l i < 2 ^ 52 := fun l hl i hi => by
    rw [e10 l hl i hi]; exact (u₂ l hl i hi).2
  obtain bV : ∀ l < 4, ∀ i < 5, lanes s₃ 5 l i < 2 ^ 52 := fun l hl i hi => by
    rw [u₃ l hl i hi]; split
    · split <;> decide
    · exact (u₂ l hl i hi).2
  refine WP.mono (mulG1_wp hs₃.rdi (scr_ctx hs₃) (fun l hl i hi => by rw [e0 l hl i hi]; exact hy l hl i hi) bU bV)
    fun s₄ ⟨v₄, m₄, u₄, k₄⟩ => ?_
  obtain K : Kept base s s₄ :=
    (((Kept.vm v₁ m₁).trans (Kept.vm v₂ m₂)).trans (Kept.vm v₃ m₃)).trans (Kept.vm v₄ m₄)
  obtain e10' := lanes_keep (s := s₃) (s' := s₄) (r0 := 10) (fun r _ h1 h2 l hl => k₄ r (by omega_using [h2]) (by omega_using [h1]) l hl)
    (by decide)
  -- the operands
  obtain fU : ∀ l < 4, fe5 (lanes s₃ 10 l) = fe5 (fun i => opU (lanes s 0) l i) := fun l hl => by
    rw [fe5_congr (fun i hi => e10 l hl i hi), fe5_congr (fun i hi => (u₂ l hl i hi).1),
      fe5_carry _ (u₁ l hl 4 (by decide)).2]
    exact fe5_congr fun i hi => (u₁ l hl i hi).1
  obtain hle : ∀ l < 4, ∀ i < 5, lanes s 0 l i ≤ kbv i := fun l hl i hi => le_kbv i (hy l hl i hi)
  obtain f0 : fe5 (fun i => opU (lanes s 0) 0 i) = fe5 (lanes s 0 1) := fe5_congr fun _ _ => rfl
  obtain f1 : fe5 (fun i => opU (lanes s 0) 1 i) = fe5 (lanes s 0 1) - fe5 (lanes s 0 0) :=
    fe5_sub (fun _ _ => rfl) (hle 0 (by decide))
  obtain f2 : fe5 (fun i => opU (lanes s 0) 2 i) = fe5 (lanes s 0 3) + fe5 (lanes s 0 2) := fe5_add fun _ _ => rfl
  obtain f3 : fe5 (fun i => opU (lanes s 0) 3 i) = fe5 (lanes s 0 3) - fe5 (lanes s 0 2) :=
    fe5_sub (fun _ _ => rfl) (hle 2 (by decide))
  obtain fP : ∀ l < 4, fe5 (fun i => mulNat (lanes s₃ 10 l) (lanes s₃ 5 l) i) =
      fe5 (fun i => opU (lanes s 0) l i) * fe5 (lanes s₃ 5 l) := fun l hl => by
    rw [fe5_mul (bU l hl) (bV l hl), fU l hl]
  obtain fV : ∀ l < 4, 2 ≤ l → fe5 (lanes s₃ 5 l) = fe5 (fun i => opU (lanes s 0) l i) := fun l hl h2 => by
    rw [← fU l hl]
    exact fe5_congr fun i hi => by rw [u₃ l hl i hi, ite_eq_right (by omega_using [h2]), e10 l hl i hi]
  obtain fS : ∀ l < 4, 2 ≤ l → fe5 (lanes s₄ 0 l) =
      fe5 (fun i => opU (lanes s 0) l i) * fe5 (fun i => opU (lanes s 0) l i) := fun l hl h2 => by
    rw [fe5_congr (y := fun i => mulNat (lanes s₃ 10 l) (lanes s₃ 5 l) i) (fun i hi => by
      rw [(u₄ l hl i hi).1, ite_eq_right (by omega_using [h2]), Nat.zero_add]), fP l hl, fV l hl h2]
  obtain fA : ∀ l < 2, fe5 (lanes s₄ 0 l) = fe5 (lanes s 0 l) +
      fe5 (fun i => opU (lanes s 0) l i) * fe5 (lanes s₃ 5 l) := fun l hl => by
    rw [← fP l (by omega_using [hl])]
    exact fe5_add fun i hi => by
      rw [(u₄ l (by omega_using [hl]) i hi).1, ite_eq_left ⟨rfl, hl⟩, e0 l (by omega_using [hl]) i hi]
  obtain v0 : fe5 (lanes s₃ 5 0) = 0 := by
    rw [← fe5_zero]; exact fe5_congr fun i hi => by rw [u₃ 0 (by decide) i hi]; simp
  obtain v1 : fe5 (lanes s₃ 5 1) = Spec.X25519.a24 := by
    rw [← fe5_a24]; exact fe5_congr fun i hi => by rw [u₃ 1 (by decide) i hi]; simp
  refine ⟨K, fun l hl i hi => ⟨(u₄ l hl i hi).2.1, by rw [e10' l hl i hi]; exact bU l hl i hi⟩,
    by rw [fe5_congr (e10' 0 (by decide)), fU 0 (by decide), f0],
    by rw [fe5_congr (e10' 1 (by decide)), fU 1 (by decide), f1],
    by rw [fA 0 (by decide), v0, Fin.mul_zero, Fin.add_zero],
    by rw [fA 1 (by decide), v1, f1],
    by rw [fS 2 (by decide) (by decide), f2], by rw [fS 3 (by decide) (by decide), f3]⟩

/-- Stage 3 and its product, with stage 2's first operand in `ymm10–ymm14`. -/
theorem part3_ok {s : State} {base : Addr} {x1 : Nat → Nat} (hs : Scr s base) (hk : Consts s.mem base x1)
    (hy : ∀ l < 4, ∀ i < 5, lanes s 0 l i < 2 ^ 62 ∧ lanes s 10 l i < 2 ^ 52) :
    WP isa (.block (stage3 ++ mulG false)) s fun s' => Kept base s s' ∧
      (∀ l < 4, ∀ i < 5, lanes s' 0 l i < 2 ^ 61) ∧
      fe5 (lanes s' 0 0) = fe5 (lanes s 10 0) * fe5 (lanes s 0 0) ∧
      fe5 (lanes s' 0 1) = fe5 (lanes s 10 1) * fe5 (lanes s 0 1) ∧
      fe5 (lanes s' 0 2) = fe5 (lanes s 0 2) * 1 ∧
      fe5 (lanes s' 0 3) = fe5 (lanes s 0 3) * fe5 x1 := by
  have hr := hs.rdi
  simp only [stage3, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (carryR_wp hr (scr_ctx hs) hk.c fun l hl i hi => by have := (hy l hl i hi).1; omega_using [this])
    fun s₁ ⟨v₁, m₁, u₁, k₁⟩ => ?_
  obtain hs₁ := scr_of hs (vm_gpr v₁) (vm_wr v₁)
  obtain hk₁ : Consts s₁.mem base x1 := by rw [m₁]; exact hk
  obtain e10 := lanes_keep (s := s) (s' := s₁) (r0 := 10) (fun r _ h1 h2 l hl => k₁ r (by omega_using [h2]) h1 l hl) (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (s3b_wp hs₁.rdi (scr_ctx hs₁) hk₁) fun s₂ ⟨v₂, m₂, u₂⟩ => ?_
  obtain hs₂ := scr_of hs₁ (vm_gpr v₂) (vm_wr v₂)
  obtain bU : ∀ l < 4, ∀ i < 5, lanes s₂ 10 l i < 2 ^ 52 := fun l hl i hi => by
    rw [(u₂ l hl i hi).1]; split
    · rw [e10 l hl i hi]; exact (hy l hl i hi).2
    · exact (u₁ l hl i hi).2
  obtain bV : ∀ l < 4, ∀ i < 5, lanes s₂ 5 l i < 2 ^ 52 := fun l hl i hi => by
    rw [(u₂ l hl i hi).2]; split
    · exact (u₁ l hl i hi).2
    · split
      · exact hk.x1 i hi
      · split <;> decide
  refine WP.mono (mulG0_wp hs₂.rdi (scr_ctx hs₂) bU bV) fun s₃ ⟨⟨v₃, m₃, u₃, _⟩, _⟩ => ?_
  obtain K : Kept base s s₃ := ((Kept.vm v₁ m₁).trans (Kept.vm v₂ m₂)).trans (Kept.vm v₃ m₃)
  obtain fC : ∀ l < 4, fe5 (lanes s₁ 0 l) = fe5 (lanes s 0 l) := fun l hl => by
    rw [fe5_congr (fun i hi => (u₁ l hl i hi).1), fe5_carry _ (by have := (hy l hl 4 (by decide)).1; omega_using [this])]
  obtain fM : ∀ l < 4, fe5 (lanes s₃ 0 l) = fe5 (lanes s₂ 10 l) * fe5 (lanes s₂ 5 l) := fun l hl => by
    rw [fe5_congr (y := fun i => mulNat (lanes s₂ 10 l) (lanes s₂ 5 l) i) (fun i hi => by
      rw [(u₃ l hl i hi).1]; simp), fe5_mul (bU l hl) (bV l hl)]
  obtain fU : ∀ l < 2, fe5 (lanes s₂ 10 l) = fe5 (lanes s 10 l) := fun l hl =>
    fe5_congr fun i hi => by rw [(u₂ l (by omega_using [hl]) i hi).1, ite_eq_left hl, e10 l (by omega_using [hl]) i hi]
  obtain fU' : ∀ l < 4, 2 ≤ l → fe5 (lanes s₂ 10 l) = fe5 (lanes s 0 l) := fun l hl h2 => by
    rw [← fC l hl]
    exact fe5_congr fun i hi => by rw [(u₂ l hl i hi).1, ite_eq_right (by omega_using [h2])]
  obtain fV : ∀ l < 2, fe5 (lanes s₂ 5 l) = fe5 (lanes s 0 l) := fun l hl => by
    rw [← fC l (by omega_using [hl])]
    exact fe5_congr fun i hi => by rw [(u₂ l (by omega_using [hl]) i hi).2, ite_eq_left hl]
  obtain v2 : fe5 (lanes s₂ 5 2) = 1 := by
    rw [← fe5_one]; exact fe5_congr fun i hi => by rw [(u₂ 2 (by decide) i hi).2]; simp
  obtain v3 : fe5 (lanes s₂ 5 3) = fe5 x1 :=
    fe5_congr fun i hi => by rw [(u₂ 3 (by decide) i hi).2]; simp
  refine ⟨K, fun l hl i hi => (u₃ l hl i hi).2.2 rfl,
    by rw [fM 0 (by decide), fU 0 (by decide), fV 0 (by decide)],
    by rw [fM 1 (by decide), fU 1 (by decide), fV 1 (by decide)],
    by rw [fM 2 (by decide), fU' 2 (by decide) (by decide), v2],
    by rw [fM 3 (by decide), fU' 3 (by decide) (by decide), v3]⟩

end VG.Proof.X25519.X86_64.Ifma

end

/-!
# X25519 on x86-64 with AVX512_IFMA: the ladder's loop

The loop invariant (`VInv`): the counter `rbx` counts down to `n`, the lanes
of `ymm0–ymm4` hold the ladder's `(x₂, z₂, x₃, z₃)` after the bits 254 down to
`n`, and `swap` its `swap`; since the loop's start only the registers `rax`,
`rbx`, `rcx`, `rdx`, the vector registers, `swap` and the operand slots
changed.
-/

@[expose] public section

namespace VG.Proof.X25519.X86_64.Ifma

open VG VG.X86_64 VG.Impl.X25519.X86_64 VG.Impl.X25519.X86_64.Ifma VG.Proof.X25519 VG.Spec.X25519
open VG.Proof.X25519.X86_64 (Scr Outside Outside.mono ofs off word stepPre stepPre_ok mask
  contains_sc ofs_off' cswap_fst cswap_snd writeW_outside)
open VG.Proof.Poly1305.X86_64.Avx2 (xr qw)

/-- The bytes an iteration may change: `swap` and the operand slots. -/
def VFrame (base : Addr) (m m' : Mem) : Prop :=
  ∀ x, (ofs base x < 640 ∨ (648 ≤ ofs base x ∧ ofs base x < 1024) ∨ 1504 ≤ ofs base x) → m' x = m x

theorem VFrame.refl (base : Addr) (m : Mem) : VFrame base m m := fun _ _ => rfl

theorem VFrame.trans {base : Addr} {m₁ m₂ m₃ : Mem} (h₁ : VFrame base m₁ m₂) (h₂ : VFrame base m₂ m₃) :
    VFrame base m₁ m₃ := fun x hx => (h₂ x hx).trans (h₁ x hx)

theorem VFrame.of_slots {base : Addr} {m m' : Mem} (h : Outside base 1024 480 m m') : VFrame base m m' :=
  fun x hx => h x (by omega_using [hx])

theorem VFrame.of_swap {base : Addr} {m m' : Mem} (h : Outside base 640 8 m m') : VFrame base m m' :=
  fun x hx => h x (by omega_using [hx])

theorem Consts.of_word {m m' : Mem} {base : Addr} {x1 : Nat → Nat} (hk : Consts m base x1)
    (w : ∀ d, 1504 ≤ d → d + 8 ≤ 2208 → mq m' base d = mq m base d) : Consts m' base x1 := by
  refine ⟨fun l hl => ?_, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_, fun i hi l hl => ?_,
    fun i hi l hl => ?_, hk.x1, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_,
    fun l hl => ?_⟩
  · rw [w _ (by simp only [KM]; omega_using []) (by simp only [KM]; omega_using [hl])]; exact hk.km l hl
  · rw [w _ (by simp only [K19]; omega_using []) (by simp only [K19]; omega_using [hl])]; exact hk.k19 l hl
  · rw [w _ (by simp only [KB0]; omega_using []) (by simp only [KB0]; omega_using [hl])]; exact hk.kb0 l hl
  · rw [w _ (by simp only [KB1]; omega_using []) (by simp only [KB1]; omega_using [hl])]; exact hk.kb1 l hl
  · rw [slotv, w _ (by simp only [KA24]; omega_using []) (by simp only [KA24]; omega_using [hi, hl])]; exact hk.a24 i hi l hl
  · rw [slotv, w _ (by simp only [KX1]; omega_using []) (by simp only [KX1]; omega_using [hi, hl])]; exact hk.kx1 i hi l hl
  · rw [w _ (by simp only [K13]; omega_using []) (by simp only [K13]; omega_using [hl])]; exact hk.k13 l hl
  · rw [w _ (by simp only [K26]; omega_using []) (by simp only [K26]; omega_using [hl])]; exact hk.k26 l hl
  · rw [w _ (by simp only [K39]; omega_using []) (by simp only [K39]; omega_using [hl])]; exact hk.k39 l hl
  · rw [w _ (by simp only [K4D]; omega_using []) (by simp only [K4D]; omega_using [hl])]; exact hk.k4d l hl
  · rw [w _ (by simp only [KIU]; omega_using []) (by simp only [KIU]; omega_using [hl])]; exact hk.kiu l hl
  · rw [w _ (by simp only [KIV]; omega_using []) (by simp only [KIV]; omega_using [hl])]; exact hk.kiv l hl

theorem Consts.of_frame {m m' : Mem} {base : Addr} {x1 : Nat → Nat} (hk : Consts m base x1)
    (h : VFrame base m m') : Consts m' base x1 :=
  hk.of_word fun d h1 h2 => by
    rw [mq_eq_word, mq_eq_word]
    exact (Mem.readW_congr fun i hi => (h _ (by
      right; right; rw [VG.Proof.X25519.X86_64.ofs_off base (by omega_using [h2, hi])]; omega_using [h1])).symm).symm

/-- The loop invariant, with the counter `rbx = n`. -/
structure VInv (base : Addr) (k : Nat) (u : Fe) (x1 : Nat → Nat) (s₀ s : State) (n : Nat) : Prop where
  scr : Scr s base
  gpr : ∀ r, r ∉ [.rax, .rbx, .rcx, .rdx] → s.gpr r = s₀.gpr r
  rbx : s.gpr .rbx = BitVec.ofNat 64 n
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  mem : VFrame base s₀.mem s.mem
  consts : Consts s.mem base x1
  hx1 : fe5 x1 = u
  swap : word s.mem base SWAP = BitVec.ofNat 64 (ladderAfter k u n).swap
  lim : ∀ l < 4, ∀ i < 5, lanes s 0 l i < 2 ^ 61
  x2 : fe5 (lanes s 0 0) = (ladderAfter k u n).x2
  z2 : fe5 (lanes s 0 1) = (ladderAfter k u n).z2
  x3 : fe5 (lanes s 0 2) = (ladderAfter k u n).x3
  z3 : fe5 (lanes s 0 3) = (ladderAfter k u n).z3

theorem vstep_eq : vstep = stepPre ++ (vmask ++ ((stage1 ++ mulG false) ++ ((stage2 ++ mulG true) ++
    ((stage3 ++ mulG false) ++ ([.alu .test .rbx (.reg .rbx)] : List Instr))))) := by
  simp only [vstep, stepPre, List.append_assoc, List.cons_append, List.nil_append]

theorem lanes_of_vec {s s' : State} (hx : s'.xmm = s.xmm) (hy : s'.ymmHi = s.ymmHi) (r l i : Nat) :
    lanes s' r l i = lanes s r l i := by
  simp only [lanes, qw, State.lane, hx, hy]

theorem xor2_lt : ∀ l < 4, l ^^^ 2 < 4 := by decide

/-- One iteration: from the state after the bits down to `n + 1` to the state
after the bits down to `n`. -/
theorem vstep_ok {s₀ s : State} {base : Addr} {k : Nat} {u : Fe} {x1 : Nat → Nat} {n : Nat} (hn : n < 255)
    (hbits : ∀ t < 255, s₀.mem (off base (BITS + t)) = BitVec.ofNat 8 (bit k t))
    (hi : VInv base k u x1 s₀ s (n + 1)) :
    WP isa (.block vstep) s fun s' => VInv base k u x1 s₀ s' n ∧ s'.zf = some (decide (n = 0)) := by
  have hs := hi.scr
  have hbit : s.mem (off base (BITS + n)) = BitVec.ofNat 8 (bit k n) := by
    rw [hi.mem _ (by rw [ofs_off' base (by simp only [BITS]; omega_using [hn])]; simp only [BITS]; omega_using [hn])]
    exact hbits n hn
  have hsw := ladderAfter_swap_le k u (n := n + 1) (by omega_using [hn])
  rw [vstep_eq, WP.block_append_iff]
  refine WP.mono (stepPre_ok hs hn hi.rbx (by have := bit_le k n; omega_using [this]) (by omega_using [hsw]) hbit hi.swap)
    fun s₁ ⟨b₁, m₁, g₁, rd₁, wr₁, mem₁, x₁, y₁⟩ => ?_
  have hs₁ : Scr s₁ base := ⟨(g₁ _ (by decide)).trans hs.rdi, wr₁ ▸ hs.wr, hs.nowrap⟩
  have o₁ : Outside base 640 8 s.mem s₁.mem := by
    rw [mem₁]; exact writeW_outside _ _ _ (by omega_using [])
  have hk₁ := hi.consts.of_frame (VFrame.of_swap o₁)
  rw [WP.block_append_iff]
  refine WP.mono (mk_wp (scr_ctx hs₁)) fun s₂ ⟨v₂, mm₂, u₂, k₂⟩ => ?_
  have hs₂ := scr_of hs₁ (vm_gpr v₂) (vm_wr v₂)
  have hk₂ : Consts s₂.mem base x1 := by rw [mm₂]; exact hk₁
  have e₂ : ∀ l < 4, ∀ i < 5, lanes s₂ 0 l i = lanes s 0 l i := fun l hl i hi' => by
    rw [lanes_keep (s := s₁) (s' := s₂) (r0 := 0) (fun r _ _ h2 l hl => k₂ r (by omega_using [h2]) l hl) (by decide) l hl i hi']
    exact lanes_of_vec x₁ y₁ 0 l i
  have lim₂ : ∀ l < 4, ∀ i < 5, lanes s₂ 0 l i < 2 ^ 61 := fun l hl i hi' => by
    rw [e₂ l hl i hi']; exact hi.lim l hl i hi'
  rw [WP.block_append_iff]
  refine WP.mono (part1_ok hs₂ hk₂ lim₂ fun l hl => (u₂ l hl).trans m₁) fun s₃ ⟨K₃, lim₃, a₃, b₃, c₃, d₃⟩ => ?_
  have hs₃ := scr_of hs₂ K₃.gpr K₃.wr
  have hk₃ := hk₂.of_frame (VFrame.of_slots K₃.mem)
  rw [WP.block_append_iff]
  refine WP.mono (part2_ok hs₃ hk₃ lim₃) fun s₄ ⟨K₄, lim₄, p₄, q₄, a₄, b₄, c₄, d₄⟩ => ?_
  have hs₄ := scr_of hs₃ K₄.gpr K₄.wr
  have hk₄ := hk₃.of_frame (VFrame.of_slots K₄.mem)
  rw [WP.block_append_iff]
  refine WP.mono (part3_ok hs₄ hk₄ lim₄) fun s₅ ⟨K₅, lim₅, a₅, b₅, c₅, d₅⟩ => ?_
  have hs₅ := scr_of hs₄ K₅.gpr K₅.wr
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, Option.bind_some,
    Option.some.injEq, exists_eq_left']
  have rbx₅ : s₅.gpr .rbx = BitVec.ofNat 64 n := by rw [K₅.gpr, K₄.gpr, K₃.gpr, vm_gpr v₂, b₁]
  have zf : (BitVec.ofNat 64 n &&& BitVec.ofNat 64 n == 0) = decide (n = 0) := by
    rw [BitVec.and_self]
    rcases Nat.eq_zero_or_pos n with rfl | h
    · rfl
    · rw [decide_eq_false (by omega_using [h])]
      apply beq_false_of_ne
      intro h'
      have := congrArg BitVec.toNat h'
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hn])] at this
      exact absurd this (by simp; omega_using [h])
  -- the field elements
  have fsw : ∀ l < 4, fe5 (lanes s₂ 0 (swl (decide ((ladderAfter k u (n + 1)).swap ^^^ bit k n = 1)) l)) =
      fe5 (lanes s 0 (if decide ((ladderAfter k u (n + 1)).swap ^^^ bit k n = 1) then l ^^^ 2 else l)) :=
    fun l hl => fe5_congr fun i hi' =>
      e₂ _ (by simp only [swl]; split <;> [exact xor2_lt l hl; exact hl]) i hi'
  have L := ladderAfter_step k u hn
  have F : VFrame base s.mem s₅.mem :=
    (((VFrame.of_swap o₁).trans (by rw [mm₂]; exact VFrame.refl _ _)).trans
      (VFrame.of_slots K₃.mem)).trans ((VFrame.of_slots K₄.mem).trans (VFrame.of_slots K₅.mem))
  have hl5 : ∀ l, lanes (arithFlags s₅ (s₅.gpr .rbx &&& s₅.gpr .rbx) false false) 0 l = lanes s₅ 0 l :=
    fun l => funext fun i => lanes_of_vec rfl rfl 0 l i
  have hsw0 : fe5 (lanes s₂ 0 (swl (decide ((ladderAfter k u (n + 1)).swap ^^^ bit k n = 1)) 0)) =
      (cswap ((ladderAfter k u (n + 1)).swap ^^^ bit k n)
      (ladderAfter k u (n + 1)).x2 (ladderAfter k u (n + 1)).x3).1 := by
    rw [fsw 0 (by decide), cswap_fst]; split <;> simp only [show (0 : Nat) ^^^ 2 = 2 by decide, hi.x2, hi.x3]
  have hsw1 : fe5 (lanes s₂ 0 (swl (decide ((ladderAfter k u (n + 1)).swap ^^^ bit k n = 1)) 1)) =
      (cswap ((ladderAfter k u (n + 1)).swap ^^^ bit k n)
      (ladderAfter k u (n + 1)).z2 (ladderAfter k u (n + 1)).z3).1 := by
    rw [fsw 1 (by decide), cswap_fst]; split <;> simp only [show (1 : Nat) ^^^ 2 = 3 by decide, hi.z2, hi.z3]
  have hsw2 : fe5 (lanes s₂ 0 (swl (decide ((ladderAfter k u (n + 1)).swap ^^^ bit k n = 1)) 2)) =
      (cswap ((ladderAfter k u (n + 1)).swap ^^^ bit k n)
      (ladderAfter k u (n + 1)).x2 (ladderAfter k u (n + 1)).x3).2 := by
    rw [fsw 2 (by decide), cswap_snd]; split <;> simp only [show (2 : Nat) ^^^ 2 = 0 by decide, hi.x2, hi.x3]
  have hsw3 : fe5 (lanes s₂ 0 (swl (decide ((ladderAfter k u (n + 1)).swap ^^^ bit k n = 1)) 3)) =
      (cswap ((ladderAfter k u (n + 1)).swap ^^^ bit k n)
      (ladderAfter k u (n + 1)).z2 (ladderAfter k u (n + 1)).z3).2 := by
    rw [fsw 3 (by decide), cswap_snd]; split <;> simp only [show (3 : Nat) ^^^ 2 = 1 by decide, hi.z2, hi.z3]
  refine ⟨⟨⟨by rw [RegUpd.gpr_arithFlags]; exact hs₅.rdi, by rw [RegUpd.wr_arithFlags]; exact hs₅.wr,
    hs₅.nowrap⟩, fun r hr => ?_, ?_, ?_, ?_, ?_, ?_, hi.hx1, ?_, lim₅, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [RegUpd.gpr_arithFlags, K₅.gpr, K₄.gpr, K₃.gpr, vm_gpr v₂,
      g₁ r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; grind), hi.gpr r hr]
  · rw [RegUpd.gpr_arithFlags, rbx₅]
  · rw [RegUpd.rd_arithFlags, K₅.rd, K₄.rd, K₃.rd, vm_rd v₂, rd₁, hi.rd]
  · rw [RegUpd.wr_arithFlags, K₅.wr, K₄.wr, K₃.wr, vm_wr v₂, wr₁, hi.wr]
  · rw [RegUpd.mem_arithFlags]; exact hi.mem.trans F
  · rw [RegUpd.mem_arithFlags]; exact hk₄.of_frame (VFrame.of_slots K₅.mem)
  · rw [RegUpd.mem_arithFlags]
    have w₁ : word s₅.mem base SWAP = word s₁.mem base SWAP := by
      have O : Outside base 1024 480 s₂.mem s₅.mem := (K₃.mem.trans K₄.mem).trans K₅.mem
      rw [O.word (by simp only [SWAP]; omega_using []) (by simp only [SWAP]; omega_using []), mm₂]
    rw [w₁, mem₁, L]
    simp only [VG.Proof.X25519.X86_64.word, Mem.readW_writeW_self64]
    rfl
  -- the ladder's formulas
  all_goals try rw [RegUpd.zf_arithFlags, rbx₅, zf]
  all_goals try simp only [hl5]
  all_goals rw [L, ladderStep_eq]
  all_goals simp only []
  · rw [a₅, p₄, a₄, b₃, a₃, hsw0, hsw1]
  · rw [b₅, q₄, b₄, b₃, a₃, hsw0, hsw1, Fin.mul_comm _ Spec.X25519.a24]
  · rw [c₅, c₄, d₃, c₃, hsw0, hsw1, hsw2, hsw3, Fin.mul_one]
  · rw [d₅, d₄, d₃, c₃, hsw0, hsw1, hsw2, hsw3, hi.hx1, Fin.mul_comm _ u]

end VG.Proof.X25519.X86_64.Ifma

end

/-!
# X25519 on x86-64 with AVX512_IFMA: the ladder

`vladder`: `vsetup`, then the loop and `vfinish`, leaves
the ladder's final `(x₂, z₂, x₃, z₃)` in the slots `x2, z2, x3, z3`, and its
`swap` at `SWAP`, as `vg_x25519`'s ladder does (`LPost`).
-/

@[expose] public section

namespace VG.Proof.X25519.X86_64.Ifma

open VG VG.X86_64 VG.Impl.X25519.X86_64 VG.Impl.X25519.X86_64.Ifma VG.Proof.X25519 VG.Spec.X25519
open VG.Proof.X25519.X86_64 (Scr Outside Outside.mono ofs off word val4 F E fe clob contains_sc ea_sc
  writeW_outside LPost)
open VG.Proof.Poly1305.X86_64.Avx2 (xr qw)

/-! ## The loop -/

/-- The ladder's loop, from the counter `n ≥ 1` down to 0. -/
theorem vloop_ok {s₀ : State} {base : Addr} {k : Nat} {u : Fe} {x1 : Nat → Nat}
    (hbits : ∀ t < 255, s₀.mem (off base (BITS + t)) = BitVec.ofNat 8 (bit k t)) :
    ∀ n, ∀ s, 1 ≤ n → n ≤ 255 → VInv base k u x1 s₀ s n →
      WP isa (.loop (.block vstep) .ne) s fun s' => VInv base k u x1 s₀ s' 0 := by
  intro n s h1 h2 hi
  refine WP.loop (M := isa) (body := .block vstep) (c := .ne)
    (Q := fun s' => VInv base k u x1 s₀ s' 0)
    (fun m (s : State) => 1 ≤ m ∧ m ≤ 255 ∧ VInv base k u x1 s₀ s m) ?_ n s ⟨h1, h2, hi⟩
  intro m s ⟨h1, h2, hi⟩
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega_arith⟩
  refine WP.mono (vstep_ok (by omega_arith) hbits hi) fun s' ⟨hi', hz⟩ => ?_
  simp only [eval, hz, Option.map_some]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact .inl ⟨rfl, hi'⟩
  · refine .inr ⟨by simp only [decide_eq_false (by omega_arith : ¬m = 0), Bool.not_false], m, by omega_arith,
      by omega_arith, by omega_arith, hi'⟩

/-! ## The ladder -/

theorem movRbx_wp (s : State) :
    WP isa (.block [.mov32 .rbx (.imm 255)]) s fun s' =>
      s'.gpr .rbx = BitVec.ofNat 64 255 ∧ (∀ r, r ≠ .rbx → s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧
        s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.xmm = s.xmm ∧ s'.ymmHi = s.ymmHi := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc32, Option.map_some,
    State.setReg32, Option.some.injEq, exists_eq_left', RegUpd.gpr_setReg_self]
  exact ⟨rfl, fun r hr => by simp only [RegUpd.gpr_setReg, hr, ite_false], rfl, rfl, rfl, rfl, rfl⟩

theorem fe5_one' : fe5 (fun i => if i = 0 then 1 else 0) = 1 := fe5_one

/-- The ladder: from the words of `x₁` at `X1` and `swap = 0`, the ladder's
final state. -/
theorem vladder_ok {s₀ : State} {base : Addr} {k : Nat} {u : Fe} (hs : Scr s₀ base)
    (hbits : ∀ t < 255, s₀.mem (off base (BITS + t)) = BitVec.ofNat 8 (bit k t))
    (hx1 : E s₀.mem base 2 = u) (hsw : word s₀.mem base SWAP = 0) :
    WP isa vladder s₀ (LPost base k u s₀) := by
  refine WP.seq (WP.mono (vsetup_wp hs) fun s₁ ⟨g₁, rd₁, wr₁, mx₁, o₁, hk₁, l₁⟩ => ?_)
  have hs₁ : Scr s₁ base := ⟨by rw [g₁ _ (by decide)]; exact hs.rdi, by rw [wr₁]; exact hs.wr, hs.nowrap⟩
  refine WP.seq (WP.mono (movRbx_wp s₁) fun s₄ ⟨b₄, g₄, m₄, rd₄, wr₄, x₄, y₄⟩ => ?_)
  have hs₄ : Scr s₄ base := ⟨by rw [g₄ _ (by decide)]; exact hs₁.rdi, by rw [wr₄]; exact hs₁.wr, hs.nowrap⟩
  -- memory up to the loop
  have O₄ : Outside base 64 2152 s₀.mem s₄.mem := by rw [m₄]; exact o₁.mono (by decide) (by decide)
  have hk₄ : Consts s₄.mem base (xl s₀.mem base) := by rw [m₄]; exact hk₁
  have lan₄ : ∀ l < 4, ∀ i < 5, lanes s₄ 0 l i =
      if l = 2 then xl s₀.mem base i else if i = 0 ∧ (l = 0 ∨ l = 3) then 1 else 0 := fun l hl i hi => by
    rw [lanes_of_vec x₄ y₄, l₁ l hl i hi]
  have bits₄ : ∀ t < 255, s₄.mem (off base (BITS + t)) = BitVec.ofNat 8 (bit k t) := fun t ht => by
    have ho : ofs base (off base (BITS + t)) = BITS + t :=
      VG.Proof.X25519.X86_64.ofs_off' base (by simp only [BITS]; omega_arith)
    rw [m₄, o₁ _ (by rw [ho]; simp only [BITS]; omega_arith)]
    exact hbits t ht
  have fx1 : fe5 (xl s₀.mem base) = u := by
    rw [← hx1]
    show toFe _ = toFe _
    congr 1
    rw [xl, limbNat_lv _ (fun k _ => BitVec.isLt _)]
    rfl
  have I : VInv base k u (xl s₀.mem base) s₄ s₄ 255 := by
    refine ⟨hs₄, fun _ _ => rfl, b₄, rfl, rfl, VFrame.refl _ _, hk₄, fx1, ?_, fun l hl i hi => ?_, ?_, ?_, ?_, ?_⟩
    · show word s₄.mem base SWAP = BitVec.ofNat 64 0
      rw [m₄, o₁.word (by simp only [SWAP]; omega_arith) (by simp only [SWAP]; omega_arith), hsw]; rfl
    · rw [lan₄ l hl i hi]; have := hk₄.x1 i hi; split <;> [omega_arith; split <;> omega_arith]
    · rw [fe5_congr (fun i hi => lan₄ 0 (by decide) i hi)]; exact fe5_one'
    · rw [fe5_congr (fun i hi => lan₄ 1 (by decide) i hi)]; simp only [Nat.one_ne_zero, false_or,
        show (1 : Nat) ≠ 3 by decide, and_false, ite_false]; exact fe5_zero
    · rw [fe5_congr (fun i hi => lan₄ 2 (by decide) i hi)]; simp only [ite_true]; exact fx1
    · rw [fe5_congr (fun i hi => lan₄ 3 (by decide) i hi)]
      simp only [show (3 : Nat) ≠ 2 by decide, ite_false, or_true, and_true]; exact fe5_one'
  refine WP.seq (WP.mono (vloop_ok bits₄ 255 s₄ (by decide) (by decide) I) fun s₅ V => ?_)
  refine WP.mono (vfinish_wp V.scr V.consts V.lim) fun s₆ ⟨g₆, rd₆, wr₆, _, o₆, f₆⟩ => ?_
  have hs₆ : Scr s₆ base := ⟨by rw [g₆]; exact V.scr.rdi, by rw [wr₆]; exact V.scr.wr, hs.nowrap⟩
  have fe6 : ∀ m (hm : m < 4), E s₆.mem base ⟨3 + m, by omega_arith⟩ = fe5 (lanes s₅ 0 m) := fun m hm => by
    show toFe (fe s₆.mem base (32 * (3 + m))) = _
    have := f₆ m hm
    simp only [X2] at this
    rw [show 32 * (3 + m) = 96 + 32 * m by omega_arith]
    exact this
  refine LPost.of hs₆ (fun r hr hb => ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have h1 : r ∉ cregs := fun h => hr (by simp only [cregs, clob, List.mem_cons] at h ⊢; grind)
    have h4 : r ∉ [Reg.rax, .rbx, .rcx, .rdx] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      intro h
      rcases h with h | h | h | h <;> subst h
      · exact hr (by decide)
      · exact hb rfl
      · exact hr (by decide)
      · exact hr (by decide)
    rw [g₆, V.gpr r h4, g₄ r hb, g₁ r h1]
  · rw [rd₆, V.rd, rd₄, rd₁]
  · rw [wr₆, V.wr, wr₄, wr₁]
  · have F₅ : Outside base 64 2152 s₄.mem s₅.mem := fun x hx => V.mem x (by omega_arith)
    exact (O₄.trans F₅).trans (o₆.mono (by decide) (by decide))
  · exact (fe6 0 (by decide)).trans V.x2
  · exact (fe6 1 (by decide)).trans V.z2
  · exact (fe6 2 (by decide)).trans V.x3
  · exact (fe6 3 (by decide)).trans V.z3
  · rw [o₆.word (by simp only [SWAP]; omega_arith) (by simp only [SWAP]; omega_arith)]
    exact V.swap

end VG.Proof.X25519.X86_64.Ifma

end

/-!
# X25519 on x86-64 with AVX512_IFMA: `Verified`

The proof of `vg_x25519` (`Proof/X25519/X86_64/Main.lean`) with the ladder
`vladder` (`vladder_ok`) and the field multiplications `adx` for the
inversion's last product: correctness of the code with
`vg_gf25519_r64_invert`'s inlined from `correct_of`; MXCSR's control bits kept,
as the ladder loads MXCSR only between saving it in `r11` and loading it back
(`ctlOk`); constant time by taint tracking, which follows the call (the only
branches are on the loop counters, and every address is an argument plus a
constant or a counter); satisfiability, and the shared contract with 8 bytes
of stack, for the call's return address.
-/

@[expose] public section

namespace VG.Proof.X25519.X86_64

open VG VG.X86_64

theorem vladder_post {s : State} {base : Addr} {k : Nat} {u : Spec.X25519.Fe} (h : LPre base k u s) :
    WP isa Impl.X25519.X86_64.Ifma.vladder s (LPost base k u s) :=
  Ifma.vladder_ok h.scr h.bits h.x1 h.swap

theorem x25519Ifma_inlineOk : Impl.X25519.X86_64.x25519Ifma.InlineOk = true := by lit_decide

theorem x25519Ifma_ok [DivstepInv] (s : State) (hs : Proof.X25519.x25519X86_64.pre s) :
    ∃ t s', Exec isa Impl.X25519.X86_64.x25519Ifma.inline s t s' ∧ abiPreserved s s' ∧
      Proof.X25519.x25519X86_64.post s s' := by
  obtain ⟨t, s', he, h⟩ := correct_of adx_ok (Code.inline_of_noCalls (by lit_decide)) vladder_post
    (Pre.of s hs)
  exact ⟨t, s', he, abiPreserved_of_ctl (by lit_decide) he h.1, h.2⟩

theorem x25519Ifma_ct : ConstantTime isa Proof.X25519.x25519X86_64.pre
    Proof.X25519.x25519X86_64.pub Impl.X25519.X86_64.x25519Ifma :=
  VG.Taint.constantTime (A := taintP) { t := τX }
    (fun _ _ h₁ h₂ hp => (x25519_agree h₁ h₂ hp).toP) (by taint_decide)

theorem x25519Ifma_verified [DivstepInv] :
    Verified X86_64.target Impl.X25519.X86_64.x25519Ifma (Proof.X25519.x25519Contract X86_64.abi 8) :=
  Verified.of_inline_ct x25519Ifma_inlineOk x25519Ifma_ok x25519Ifma_ct x25519_implies8
    (fun _ h => Sig.clear_of_pre h) x25519_patch

end VG.Proof.X25519.X86_64
