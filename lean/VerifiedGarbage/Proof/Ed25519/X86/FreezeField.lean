module

public import VerifiedGarbage.Proof.Ed25519.X86.Field
import VerifiedGarbage.Proof.X25519.X86.Freeze
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
public import VerifiedGarbage.Impl.Ed25519.X86.PointEncode
public import VerifiedGarbage.Proof.Ed25519.X86.PowerEnv
import VerifiedGarbage.Proof.Ed25519.X86.ScalarCodec
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Proof.Ed25519.RootPower
public import VerifiedGarbage.Impl.Ed25519.X86.Power
public import VerifiedGarbage.Proof.X25519.X86.Field32.Call
import VerifiedGarbage.Proof.X25519.X86.Field32.Lit

/-! ### `Ed25519.X86.PointEncodeSign`, which the modules that import this one used -/

section

/-! ### `Ed25519.X86.Power`, which this module and modules that import it used -/

section

/-! The shared addition chain, by calls of `vg_gf25519_r32_mul` and
`vg_gf25519_r32_sqn` (`power250_ok`), computes the inversion and square-root powers with a few
squarings and a product each (`invert_ok`, `rootPower_ok`). -/

@[expose] public section

namespace VG.Proof.Ed25519.X86
open VG VG.X86 VG.Impl.Ed25519.X86
open VG.Proof.X25519 (pw pw_mul pw_one sqn_pw pow_pw)

theorem power250_ok {s : State} {base : BitVec 32} (hs : Ctx base s) :
    WP isa power250 s fun t => IKeep base s t ∧
      env t.mem base 15 = pw (env s.mem base 2) (2 ^ 250 - 1) ∧
      env t.mem base 14 = pw (env s.mem base 2) 11 ∧ env t.mem base 18 = env s.mem base 2 ∧
      ∀ i : Slot, i.val < 14 → env t.mem base i = env s.mem base i := by
  have hfit := hs.fit
  refine WP.mono (VG.Proof.X25519.X86.Field32.powCall_ok hs) fun t ⟨hk, hf, h1, h0, ha⟩ =>
    ⟨⟨hk.edi, hk.esp, hk.rd, hk.wr, frameWidenS hf hfit (by decide) (by decide) (by decide)⟩, h1, h0, ha,
      fun i hi => ?_⟩
  apply congrArg VG.Proof.X25519.toFe
  exact fe_frame1s hs hf (by decide) (by simp only [offset]; omega_using []) (.inl (by simp only [offset]; omega_using [hi]))

/-- Code of the chain's slots (`Field32.SSpec`), from Ed25519's working space: what `IKeep`
keeps, and the slots below 14 as they were. -/
theorem ofSSpec {s : State} {base : BitVec 32} (hs : Ctx base s) {c : Prog isa}
    {f : VG.Proof.X25519.X86.Field32.CEnv → VG.Proof.X25519.X86.Field32.CEnv}
    (h : VG.Proof.X25519.X86.Field32.SSpec 8192 base c f) :
    WP isa c s fun t => IKeep base s t ∧
      VG.Proof.X25519.X86.Field32.cenv t.mem base = f (VG.Proof.X25519.X86.Field32.cenv s.mem base) ∧
      ∀ i : Slot, i.val < 14 → env t.mem base i = env s.mem base i := by
  have hfit := hs.fit
  obtain ⟨hE, dis⟩ := hs.stk rfl (Nat.le_refl _)
  have b48 : Region.Sub (below (s.gpr .esp) 4) (callStk s) := below_sub (by decide) hE
  refine WP.mono (h s hs (by omega_using [hE]) ((dis.sub_left (Region.sub_prefix (by decide))).sub_right b48))
    fun t ⟨kt, et⟩ => ?_
  have f' : Frame [sub base 512 512, callStk s] s.mem t.mem := kt.frame.sub fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_cons_self .., fun _ h => h⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, b48⟩
  refine ⟨⟨kt.keep.edi, kt.keep.esp, kt.keep.rd, kt.keep.wr,
    frameWidenS f' hfit (by decide) (by decide) (by decide)⟩, et, fun i hi => ?_⟩
  apply congrArg VG.Proof.X25519.toFe
  exact fe_frame1s hs f' (by decide) (by simp only [offset]; omega_using []) (.inl (by simp only [offset]; omega_using [hi]))

/-- The chain's tail for the inversion: five squarings, and `z^11`. -/
theorem invert_tail (z : Spec.X25519.Fe) :
    VG.Proof.X25519.sqn (pw z (2 ^ 250 - 1)) 5 * pw z 11 = VG.Proof.X25519.invert z := by
  rw [VG.Proof.X25519.invert_eq, pow_pw, sqn_pw, pw_mul]
  exact congrArg (pw z) (by decide)

/-- The chain's tail for the square root: two squarings, and `z`. -/
theorem root_tail (z : Spec.X25519.Fe) :
    VG.Proof.X25519.sqn (pw z (2 ^ 250 - 1)) 2 * z = VG.Proof.Ed25519.rootPower z := by
  have e := pw_mul z ((2 ^ 250 - 1) * 2 ^ 2) 1
  rw [pw_one] at e
  rw [VG.Proof.Ed25519.rootPower_eq, pow_pw, sqn_pw, e]
  exact congrArg (pw z) (by decide)

open VG.Proof.X25519.X86.Field32 (csqnS cmulS) in
theorem invert_ok {s : State} {base : BitVec 32} (hs : Ctx base s) :
    WP isa invert s fun t => IKeep base s t ∧
      env t.mem base 15 = VG.Proof.X25519.invert (env s.mem base 2) ∧
      ∀ i : Slot, i.val < 14 → env t.mem base i = env s.mem base i := by
  refine WP.seq (WP.mono (power250_ok hs) fun t ⟨kt, h15, h14, _, hlow⟩ => ?_)
  refine WP.mono (ofSSpec (kt.ctx hs) ((csqnS base 1 1 5 (by decide) (by decide)).seq (cmulS base 1 1 0)))
    fun u ⟨ku, eu, ul⟩ => ⟨kt.trans ku, ?_, fun i hi => (ul i hi).trans (hlow i hi)⟩
  change VG.Proof.X25519.X86.Field32.cenv u.mem base 1 = _
  rw [eu]
  simp only [VG.Proof.X25519.X86.Field32.opMul, VG.Proof.X25519.X86.Field32.opSqn, Fun.update_self,
    Fun.update_of_ne (show (0 : VG.Proof.X25519.X86.Field32.Cs) ≠ 1 by decide)]
  change VG.Proof.X25519.sqn (env t.mem base 15) 5 * env t.mem base 14 = _
  rw [h15, h14, invert_tail]

open VG.Proof.X25519.X86.Field32 (csqnS cmulS) in
theorem rootPower_ok {s : State} {base : BitVec 32} (hs : Ctx base s) :
    WP isa Impl.Ed25519.X86.rootPower s fun t => IKeep base s t ∧
      env t.mem base 15 = VG.Proof.Ed25519.rootPower (env s.mem base 2) ∧
      ∀ i : Slot, i.val < 14 → env t.mem base i = env s.mem base i := by
  refine WP.seq (WP.mono (power250_ok hs) fun t ⟨kt, h15, _, h18, hlow⟩ => ?_)
  refine WP.mono (ofSSpec (kt.ctx hs) ((csqnS base 1 1 2 (by decide) (by decide)).seq (cmulS base 1 1 4)))
    fun u ⟨ku, eu, ul⟩ => ⟨kt.trans ku, ?_, fun i hi => (ul i hi).trans (hlow i hi)⟩
  change VG.Proof.X25519.X86.Field32.cenv u.mem base 1 = _
  rw [eu]
  simp only [VG.Proof.X25519.X86.Field32.opMul, VG.Proof.X25519.X86.Field32.opSqn, Fun.update_self,
    Fun.update_of_ne (show (4 : VG.Proof.X25519.X86.Field32.Cs) ≠ 1 by decide)]
  change VG.Proof.X25519.sqn (env t.mem base 15) 2 * env t.mem base 18 = _
  rw [h15, h18, root_tail]

/-- A product by a call of `vg_gf25519_r32_mul` (`cmul`), through the slots
19 and 20 (`OpA`, `OpB`), of slots below them: the slots below 19 as the
product written out leaves them. -/
theorem cmulE {s : State} {base : BitVec 32} (hs : Ctx base s) (o a b : Slot) (ho : o.val < 19)
    (hb : b.val < 19) :
    WP isa (Impl.X25519.X86.Field32.cmul (offset o) (offset a) (offset b)) s fun t => IKeep base s t ∧
      ∀ i : Slot, i.val < 19 → env t.mem base i = evalOp (.mul o a b) (env s.mem base) i := by
  have hfit := hs.fit
  obtain ⟨hE, dis⟩ := hs.stk rfl (Nat.le_refl _)
  have b48 : Region.Sub (below (s.gpr .esp) 4) (callStk s) := below_sub (by decide) hE
  refine WP.seq (WP.block_append (WP.mono (fieldOp_ok hs (.copy 19 a)) fun t₁ ⟨k₁, e₁⟩ =>
    WP.mono (fieldOp_ok (k₁.ctx hs) (.copy 20 b)) fun t₂ ⟨k₂, e₂⟩ => ?_))
  obtain c₂ := k₂.ctx (k₁.ctx hs)
  obtain sp₂ : t₂.gpr .esp = s.gpr .esp := k₂.keep.esp.trans k₁.keep.esp
  refine WP.seq (WP.mono (VG.Proof.X25519.X86.Field32.mulCall_ok c₂ (by rw [sp₂]; omega_using [hE])
    (by rw [sp₂]; exact (dis.sub_left (Region.sub_prefix (by decide))).sub_right b48)) fun t₃ ⟨k₃, f₃, u₃, _⟩ => ?_)
  obtain c₃ := k₃.ctx c₂
  refine WP.mono (fieldOp_ok c₃ (.copy o 19)) fun t ⟨k₄, e₄⟩ => ⟨?_, fun i hi => ?_⟩
  · have f₃' : Frame [sub base 512 512, callStk s] t₂.mem t₃.mem := f₃.sub fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨_, List.mem_cons_self .., fun _ h => h⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by rw [sp₂]; exact b48⟩
    have i₃ : IKeep base t₂ t₃ := ⟨k₃.edi, k₃.esp, k₃.rd, k₃.wr, by
      rw [callStk, sp₂]; exact frameWidenS (s := s) f₃' hfit (by decide) (by decide) (by decide)⟩
    exact ((IKeep.of_field k₁).trans (IKeep.of_field k₂)).trans (i₃.trans (IKeep.of_field k₄))
  · -- The operands, through `OpA` and `OpB`.
    have op₂ : F t₂.mem base Impl.X25519.X86.Field32.OpA = env s.mem base a := by
      change env t₂.mem base 19 = _
      rw [e₂]; simp only [evalOp, Fun.update_of_ne (show (19 : Slot) ≠ 20 by decide)]
      rw [e₁]; simp only [evalOp, Fun.update_self]
    have oq₂ : F t₂.mem base Impl.X25519.X86.Field32.OpB = env s.mem base b := by
      change env t₂.mem base 20 = _
      rw [e₂]; simp only [evalOp, Fun.update_self]
      rw [e₁]; simp only [evalOp, Fun.update_of_ne (show b ≠ 19 from fun h => by subst h; exact absurd hb (by decide))]
    -- What the call keeps of the slots below `OpA`.
    have keep₃ : ∀ j : Slot, j.val < 19 → env t₃.mem base j = env t₂.mem base j := fun j hj => by
      by_cases hl : j.val < 14
      · change VG.Proof.X25519.toFe (fe t₃.mem base (offset j)) = VG.Proof.X25519.toFe (fe t₂.mem base (offset j))
        refine congrArg VG.Proof.X25519.toFe (fe_frame1s c₂ (o := 512) (n := 512) ?_ (by decide)
          (by simp only [offset]; omega_using [hj]) (.inl (by simp only [offset]; omega_using [hl])))
        refine f₃.sub fun r hr => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ⟨_, List.mem_cons_self .., fun _ h => h⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, below_sub (by decide) (by rw [sp₂]; omega_using [hE])⟩
      · change F t₃.mem base (offset j) = F t₂.mem base (offset j)
        have hsl : isSlot 512 (offset j) = true := by
          revert hl hj; revert j; decide
        rw [u₃ _ hsl, Fun.update_of_ne (fun h => by
          have : offset j = offset 19 := h
          simp only [offset] at this; omega_using [this, hj])]
    have prod₃ : env t₃.mem base 19 = env s.mem base a * env s.mem base b := by
      change F t₃.mem base Impl.X25519.X86.Field32.OpA = _
      rw [u₃ _ VG.Proof.X25519.X86.Field32.OpA_slot, Fun.update_self, op₂, oq₂]
    rw [e₄]
    by_cases h : i = o
    · subst h; simp only [evalOp, Fun.update_self]; exact prod₃
    · simp only [evalOp, Fun.update_of_ne h]
      rw [keep₃ i hi, e₂]
      simp only [evalOp, Fun.update_of_ne (show i ≠ 20 from fun e => by subst e; exact absurd hi (by decide))]
      rw [e₁]
      simp only [evalOp, Fun.update_of_ne (show i ≠ 19 from fun e => by subst e; exact absurd hi (by decide))]

end VG.Proof.Ed25519.X86

end

end

/-! Merged from `Proof.Ed25519.X86.PointAffine`. -/

@[expose] public section

section
/-! Convert extended coordinates with the verified inversion chain. -/
namespace VG.Proof.Ed25519.X86
open VG VG.X86 VG.Impl.Ed25519.X86

theorem affine_eval (e : Env) :
    evalOps affineOps e 0 = e 0 * e 15 ∧ evalOps affineOps e 1 = e 1 * e 15 := ⟨rfl, rfl⟩
theorem pointAffine_ok {x : BitVec 32} {s : State} (hc : Ctx x s) :
    WP isa pointAffine s fun t => IKeep x s t ∧
      env t.mem x 0 = env s.mem x 0 * Spec.X25519.pow (env s.mem x 2) (Spec.X25519.P - 2) ∧
      env t.mem x 1 = env s.mem x 1 * Spec.X25519.pow (env s.mem x 2) (Spec.X25519.P - 2) := by
  refine WP.seq (WP.mono (invert_ok hc) fun u ⟨ku, eu, el⟩ => ?_)
  refine WP.mono (fieldCodeS_ok affineOps (ku.ctx hc)) fun t ⟨kt, et⟩ => ?_
  refine ⟨ku.trans (IKeep.of_fieldE kt), ?_, ?_⟩
  · rw [et, (affine_eval _).1, eu, el 0 (by decide), VG.Proof.X25519.invert_eq]
  · rw [et, (affine_eval _).2, eu, el 1 (by decide), VG.Proof.X25519.invert_eq]

end VG.Proof.Ed25519.X86
end

/-! Place the affine x parity in the high bit of the canonical y encoding. -/
namespace VG.Proof.Ed25519.X86
open VG VG.X86 VG.Impl.Ed25519.X86

theorem sign_word (w : BitVec 32) :
    (w &&& 1).rotateRight 1 = BitVec.ofNat 32 ((w.toNat % 2) * 2 ^ 31) := by
  have he : w &&& 1 = BitVec.ofNat 32 (w.toNat % 2) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, show (1 : BitVec 32).toNat = 1 from rfl,
      Nat.and_one_is_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show w.toNat % 2 < 2 ^ 32 by omega_using [])]
  rw [he]
  rcases Nat.mod_two_eq_zero_or_one w.toNat with h | h <;> rw [h] <;> decide

theorem field_parity (m : Mem) (x : BitVec 32) (o : Nat) : fe m x o % 2 = wv m x o % 2 := by
  rw [fe, num_shift]
  simp only [Nat.mul_zero, Nat.add_zero, Nat.add_mod, Nat.mul_mod,
    show 2 ^ 32 % 2 = 0 from by decide, Nat.zero_mul, Nat.mod_mod]

theorem pointSign_ok {x : BitVec 32} {s : State} (hc : Ctx x s) :
    WP isa (.block pointSign) s fun t => IKeep x s t ∧ t.mem = s.mem ∧
      t.gpr .esi = BitVec.ofNat 32 ((fe s.mem x 64 % 2) * 2 ^ 31) := by
  refine Wp.wp_ldm hc.edi (hc.inRW (by decide) (by decide)) fun a ha =>
    Wp.wp_andi fun b hb => Wp.wp_ror (by decide) fun t ht => WP.block_nil ?_
  refine ⟨(IKeep.of_counter ha).trans ((IKeep.of_counter hb).trans (IKeep.of_counter ht)),
    by rw [ht.mem, hb.mem, ha.mem], ?_⟩
  rw [ht.gpr, hb.gpr, ha.gpr, field_parity]
  exact sign_word _

theorem fe_last_write {x : BitVec 32} (m : Mem) (w : BitVec 32) (hx : x.toNat + 8192 ≤ 2 ^ 32) :
    fe (m.writeW (addr x 124) w) x 96 =
      num (fun k => wv m x (96 + 4 * k)) 7 + 2 ^ 224 * w.toNat := by
  rw [fe, num_succ]
  have h : num (fun k => wv (m.writeW (addr x 124) w) x (96 + 4 * k)) 7 =
      num (fun k => wv m x (96 + 4 * k)) 7 := num_congr fun k hk => by
    apply congrArg BitVec.toNat
    exact wd_write_ne _ _ (by omega_using [hx, hk]) (by omega_using [hx]) (Or.inl (by omega_using [hk]))
  rw [h]
  change _ + 2 ^ 224 * (wd (m.writeW (addr x 124) w) x 124).toNat = _
  rw [wd_write_self]

theorem encodeSign_ok {x : BitVec 32} {s : State} (hc : Ctx x s)
    (parity y : Nat) (hp : parity ≤ 1) (hy : y < 2 ^ 255) (hv : fe s.mem x 96 = y)
    (hs : s.gpr .esi = BitVec.ofNat 32 (parity * 2 ^ 31)) :
    WP isa (.block encodeSign) s fun t => FieldKeep x s t ∧ fe t.mem x 96 = y + parity * 2 ^ 255 := by
  have top : wv s.mem x 124 < 2 ^ 31 := by
    have h := num_digit 7 (f := fun k => wv s.mem x (96 + 4 * k)) (n := 8)
      (fun k _ => BitVec.isLt _) (by decide)
    change fe s.mem x 96 / 2 ^ 224 % 2 ^ 32 = wv s.mem x 124 at h
    rw [hv] at h
    omega_using [hy, h]
  change (s.mem.readW (addr x 124) 32).toNat < 2 ^ 31 at top
  refine Wp.wp_ldm hc.edi (hc.inRW (by decide) (by decide)) fun a ha => ?_
  refine Wp.wp_add fun b hb _ => ?_
  have kb := (updKeep ha).trans (updKeep hb)
  have cb := kb.ctx hc
  refine Wp.wp_stm cb.edi (cb.inW (by decide) (by decide)) fun t ht => WP.block_nil ?_
  have val : (b.gpr .eax).toNat = wv s.mem x 124 + parity * 2 ^ 31 := by
    rw [hb.gpr, ha.gpr, ha.other .esi (by decide), hs, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show parity * 2 ^ 31 < 2 ^ 32 by omega_using [hp]), Nat.mod_eq_of_lt (by omega_using [hp, top])]
  refine ⟨⟨kb.trans ⟨by rw [ht.gpr], by rw [ht.gpr], by rw [ht.gpr], ht.rd, ht.wr⟩, ?_⟩, ?_⟩
  · rw [ht.mem, hb.mem, ha.mem]
    exact frame_write1 (Frame.refl _ _) hc.fit (by decide) (by decide) (by decide) _
  · rw [ht.mem, hb.mem, ha.mem, fe_last_write _ _ hc.fit, val]
    have hsum : fe s.mem x 96 = num (fun k => wv s.mem x (96 + 4 * k)) 7 + 2 ^ 224 * wv s.mem x 124 := rfl
    rw [hsum] at hv
    omega_using [hv]

end VG.Proof.Ed25519.X86

end

end

/-! Canonical reduction preserves the field environment. -/

@[expose] public section

namespace VG.Proof.Ed25519.X86
open VG VG.X86 VG.Impl.Ed25519.X86
open VG.Impl.X25519.X86 (freeze T)
open VG.Proof.X25519 (toFe toFe_mod)

theorem freezeField_ok {x : BitVec 32} {s : State} (hc : Ctx x s) (a : Slot) :
    WP isa (.block (freeze (offset a))) s fun t => FieldKeep x s t ∧
      env t.mem x = env s.mem x ∧ fe t.mem x (offset a) = (env s.mem x a).val := by
  refine WP.mono (freeze_ok hc (slot_valid a)) fun t ⟨hk, hf, hv⟩ => ?_
  have fit := hc.fit
  refine ⟨⟨hk, frame_wide hc.fit4 (slot_valid a) (by decide) hf⟩, ?_, hv⟩
  funext i
  by_cases hi : i = a
  · subst i
    change toFe (fe t.mem x (offset a)) = _
    rw [hv]; exact toFe_mod _
  · apply congrArg toFe
    apply fe_frame
    intro k hk'
    apply wd_frame hf
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · have hs := slot_ne (slot_valid a) (slot_valid i) (fun h => hi (offset_inj h))
      exact sub_disj (by simp only [offset]; omega_using [fit, i.isLt, hk'])
        (by simp only [offset]; omega_using [fit, a.isLt]) (by omega_using [hs, hk'])
    · exact sub_disj (by simp only [offset]; omega_using [fit, i.isLt, hk'])
        (by simp only [T]; omega_using [fit]) (Or.inl (by simp only [offset, T]; omega_using [hk']))


/-- `freezeField_ok`, the reduction summing in `esi` (not `ebp`). -/
theorem freezeFieldS_ok {x : BitVec 32} {s : State} (hc : Ctx x s) (a : Slot) :
    WP isa (.block (freeze (offset a) .esi)) s fun t => FieldKeepE x s t ∧
      env t.mem x = env s.mem x ∧ fe t.mem x (offset a) = (env s.mem x a).val := by
  refine WP.mono (VG.Proof.X25519.X86.freezeS_ok hc (slot_valid a)) fun t ⟨hk, hf, hv⟩ => ?_
  have fit := hc.fit
  refine ⟨⟨hk, frame_wide hc.fit4 (slot_valid a) (by decide) hf⟩, ?_, hv⟩
  funext i
  by_cases hi : i = a
  · subst i
    change toFe (fe t.mem x (offset a)) = _
    rw [hv]; exact toFe_mod _
  · apply congrArg toFe
    apply fe_frame
    intro k hk'
    apply wd_frame hf
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · have hs := slot_ne (slot_valid a) (slot_valid i) (fun h => hi (offset_inj h))
      exact sub_disj (by simp only [offset]; omega_using [fit, i.isLt, hk'])
        (by simp only [offset]; omega_using [fit, a.isLt]) (by omega_using [hs, hk'])
    · exact sub_disj (by simp only [offset]; omega_using [fit, i.isLt, hk'])
        (by simp only [T]; omega_using [fit]) (Or.inl (by simp only [offset, T]; omega_using [hk']))

/-- `freezeFieldS_ok`, which also leaves the other slots' words as they were. -/
theorem freezeFieldS_keep {x : BitVec 32} {s : State} (hc : Ctx x s) (a : Slot) :
    WP isa (.block (freeze (offset a) .esi)) s fun t => FieldKeepE x s t ∧
      fe t.mem x (offset a) = (env s.mem x a).val ∧
      ∀ i : Slot, i ≠ a → fe t.mem x (offset i) = fe s.mem x (offset i) := by
  refine WP.mono (VG.Proof.X25519.X86.freezeS_ok hc (slot_valid a)) fun t ⟨hk, hf, hv⟩ => ?_
  have fit := hc.fit
  refine ⟨⟨hk, frame_wide hc.fit4 (slot_valid a) (by decide) hf⟩, hv, fun i hi => ?_⟩
  apply fe_frame
  intro k hk'
  apply wd_frame hf
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · have hs := slot_ne (slot_valid a) (slot_valid i) (fun h => hi (offset_inj h))
    exact sub_disj (by simp only [offset]; omega_using [fit, i.isLt, hk'])
      (by simp only [offset]; omega_using [fit, a.isLt]) (by omega_using [hs, hk'])
  · exact sub_disj (by simp only [offset]; omega_using [fit, i.isLt, hk'])
      (by simp only [T]; omega_using [fit]) (Or.inl (by simp only [offset, T]; omega_using [hk']))

end VG.Proof.Ed25519.X86
