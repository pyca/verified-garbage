module

-- separate module: it builds in parallel with `Label`, `Scan`, `Buf`, `Shift` and `Out`, which `Correct` also needs.

public import VerifiedGarbage.Proof.RsaOaep.RISCV64.Dc.Priv
public import VerifiedGarbage.Proof.RsaOaep.RISCV64.MgfT
import VerifiedGarbage.Proof.RsaOaep.RISCV64.Main
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RISCV64.Syms

/-!
# RSAES-OAEP decryption on RISC-V: the unmasking

Untrusted: everything here is checked by Lean. As on PPC64LE
(`Proof/RsaOaep/PPC64LE/Dc/Unmask.lean`), with encryption's MGF1
(`mgfXorT_ok`, with MGF1's hash function the table's): `unmask_ok`, the seed
unmasked with MGF1 of `maskedDB`, then `DB` with MGF1 of the seed, in `EM`'s
place. `tabS_to`, `tabS_toL`: what MGF1 and the label's hash need of
their tables, in the states the decoding runs from.
-/

@[expose] public section

namespace VG.Proof.RsaOaep.RISCV64.Dec

open VG VG.RISCV64 VG.Impl.RsaOaep.RISCV64
open VG.Impl.Hmac.Stream.RISCV64 (Hash)
open VG.Proof.Hmac.Stream.RISCV64 (HashOK)
open VG.Proof.RsaPkcs1Sig.RISCV64 (Only wp_li wp_addi wp_subi wp_add wp_sub wp_mov wp_nil)
open VG.Proof.RsaOaep (mixV srcB)
open VG.Proof.RsaOaep.RISCV64 (Base Fits SC view off off_off offs mgfXorT_ok MFit sub_k TabS stackArgAddr_eq wp_tword)

section
variable {pc : Bool} {s : State} (P : PreD pc s) {m : Mem} {rc : Nat}
include P

/-- A table that is our stack argument `j` (`j < 17`), in the region `R` of
what the function only reads, as on entry, in a state with the entry's
stack pointer, regions and statics' addresses, and memory as on entry
apart from the stack and `scratch`. -/
theorem tabS_toJ {G : Hash} {f : Fns} {j : Nat} {R : Region} (T : TabS G f j (SD s) s (stackArg s j))
    (hj : j < 17) (hR : ∀ k < 7, Region.Sub ⟨stackArg s j + BitVec.ofNat 64 (8 * k), 8⟩ R)
    (hkR : (kD pc s).Disjoint R) (hsR : (scR s).Disjoint R) {S' : State → Addr} {s' : State}
    (hm : Frame [kD pc s, scR s] s.mem s'.mem) (hsp : s'.sp = s.sp) (hrd : s'.rd = s.rd) (hsy : s'.syms = s.syms)
    (hS : SC S' s' = SC (SD s) s) : TabS G f j S' s' (stackArg s j) := by
  have hA : Region.Sub ⟨stackArgAddr s j, 8⟩ (aR pc s) := by
    rw [stackArgAddr_eq]; exact Offset.sub_base _ (by split <;> omega_using [hj])
  refine T.transfer hsp hrd hsy hS hm (fun r hr => ?_) (fun k hk r hr => ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (P.ka.sub_right hA).symm
    · exact (P.sa.sub_right hA).symm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (hkR.sub_right (hR k hk)).symm
    · exact (hsR.sub_right (hR k hk)).symm

/-- MGF1's table, as on entry. -/
theorem tabS_to {G : Hash} {f : Fns} (T : TabS G f 16 (SD s) s (stackArg s 16)) {S' : State → Addr} {s' : State}
    (hm : Frame [kD pc s, scR s] s.mem s'.mem) (hsp : s'.sp = s.sp) (hrd : s'.rd = s.rd) (hsy : s'.syms = s.syms)
    (hS : SC S' s' = SC (SD s) s) : TabS G f 16 S' s' (stackArg s 16) :=
  tabS_toJ P T (by decide) (fun k hk => Offset.sub_base _ (by show 8 * k + 8 ≤ 11 * (64 / 8); omega_using [hk])) P.kt P.st hm hsp
    hrd hsy hS

/-- The label's hash function's table, as on entry. -/
theorem tabS_toL {G : Hash} {f : Fns} (T : TabS G f 15 (SD s) s (stackArg s 15)) {S' : State → Addr} {s' : State}
    (hm : Frame [kD pc s, scR s] s.mem s'.mem) (hsp : s'.sp = s.sp) (hrd : s'.rd = s.rd) (hsy : s'.syms = s.syms)
    (hS : SC S' s' = SC (SD s) s) : TabS G f 15 S' s' (stackArg s 15) :=
  tabS_toJ P T (by decide) (fun k hk => Offset.sub_base _ (by show 8 * k + 8 ≤ 11 * (64 / 8); omega_using [hk])) P.ktl P.stl hm
    hsp hrd hsy hS

theorem tabS_wm {G : Hash} {f : Fns} (T : TabS G f 16 (SD s) s (stackArg s 16))
    (hm : Frame [kD pc s, scR s] s.mem m) : TabS G f 16 (SD s) (withMem s m) (stackArg s 16) :=
  tabS_to P T hm rfl rfl rfl rfl

theorem tabS_wmL {G : Hash} {f : Fns} (T : TabS G f 15 (SD s) s (stackArg s 15))
    (hm : Frame [kD pc s, scR s] s.mem m) : TabS G f 15 (SD s) (withMem s m) (stackArg s 15) :=
  tabS_toL P T hm rfl rfl rfl rfl

/-- EME-OAEP's unmasking, in place. -/
theorem unmask_ok {H G : Hash} (hG : HashOK G) (hF : G.F ≤ 208) {f : Fns}
    (TL : TabS H f 15 (SD s) (withMem s m) (stackArg s 15))
    (T : TabS G f 16 (SD s) (withMem s m) (stackArg s 16)) {Gs : Spec.Mgf1.Hash}
    (hGh : ∀ x, Gs.hash x = hG.SH.H.hash x) (hGl : Gs.len = G.D) (hGv : Proof.Mgf1.Valid Gs) {D : Nat}
    (hD : H.D = D) (hD0 : 0 < D) (hD64 : D ≤ 64) (hk : 2 * D + 2 ≤ kk s) {t : State}
    (h : Base (SD s) (VD s rc) (withMem s m) t) (h0 : t.gpr .a0 = BitVec.ofNat 64 D) (hsy : t.syms = s.syms)
    {rest : Prog isa} {Q : State → Prop}
    (k : ∀ t', Base (SD s) (VD s rc) (withMem s m) t' → t'.syms = s.syms → (∀ x < kk s, view t'.mem (Sd s) x =
        mixV (mixV (view t.mem (Sd s)) (Spec.Mgf1.mgf1 Gs (srcB (view t.mem (Sd s)) (1 + D) (kk s - D - 1)) D) 1 D)
          (Spec.Mgf1.mgf1 Gs (srcB (mixV (view t.mem (Sd s))
            (Spec.Mgf1.mgf1 Gs (srcB (view t.mem (Sd s)) (1 + D) (kk s - D - 1)) D) 1 D) 1 D) (kk s - D - 1))
          (1 + D) (kk s - D - 1) x) → WP isa rest t' Q) :
    WP isa (.seq (.block seedArgs) (.seq (mgfXorT f 16) (.seq (.block (lenLoad 15)) (.seq (.block dbArgs)
      (.seq (mgfXorT f 16) rest))))) t Q := by
  obtain ⟨hE, hSt, hDg, hCt, hRs⟩ := offs
  have hk2 := P.k2
  have ek : kk s = (s.gpr .a4).toNat := rfl
  have PF : Fits (SD s) (withMem s m) := fits P rfl rfl
  have h1 : ∀ {w : State}, Base (SD s) (VD s rc) (withMem s m) w → w.gpr .s1 = s.gpr .a4 := fun hw => Base.dk hw
  subst hD
  -- The seed with MGF1 of `maskedDB`.
  refine WP.seq (WP.of_syms (wp_addi (imm := oEm + 1) (h := by omega_using [hE]) fun t₁' o₁' e₁' => wp_add
    fun t₁ o₁ e₁ => wp_sub fun t₂' o₂' e₂' => wp_subi (imm := 1) fun t₂ o₂ e₂ =>
    wp_addi (imm := oEm + 1) (h := by omega_using [hE]) fun t₃ o₃ e₃ => wp_mov fun t₄ o₄ e₄ => wp_nil fun y₄ => ?_))
  have k₄ : Only [.s6, .s7, .s8, .s9] t t₄ := (o₁'.trans (o₁.trans (o₂'.trans (o₂.trans (o₃.trans o₄))))).mono
  have b₄ := h.only PF k₄
  refine WP.seq (WP.mono (mgfXorT_ok PF hG hF T hGh hGl hGv (src := 1 + H.D) (srcLen := kk s - H.D - 1)
    (dst := 1) (dstLen := H.D) ⟨by omega_using [hk2, ek, hD64], by omega_using [hD64], .inr (by omega_using []), by omega_using [hD0]⟩ b₄ (y₄.trans hsy)
    (by rw [o₄.get .s6, o₃.get .s6, o₂.get .s6, o₂'.get .s6, e₁, e₁', o₁'.get .a0, h0, h.s0, hE, Nat.zero_add]
        exact off_off _ _ _)
    (by rw [o₄.get .s7, o₃.get .s7, e₂, e₂', o₁.get .s1, o₁'.get .s1, h1 h, o₁.get .a0, o₁'.get .a0, h0,
          BitVec.sub_sub, ← BitVec.ofNat_add, sub_k (by omega_using [ek, hk])]; congr 1)
    (by rw [o₄.get .s8, e₃, o₂.get .s5, o₂'.get .s5, o₁.get .s5, o₁'.get .s5, h.s0, hE])
    (by rw [e₄, o₃.get .a0, o₂.get .a0, o₂'.get .a0, o₁.get .a0, o₁'.get .a0, h0]))
    fun t₅ ⟨⟨b₅, v₅⟩, y₅⟩ => ?_)
  -- `maskedDB` with MGF1 of the seed.
  refine WP.seq (WP.of_syms (wp_tword TL b₅ (k := 6) (by decide) (d := .a0) (is := []) fun t₅' o₅' e₅' =>
    wp_nil fun y₅' => ?_))
  have b₅' := b₅.only PF o₅'
  have g0 : t₅'.gpr .a0 = BitVec.ofNat 64 H.D := e₅'.trans TL.d
  refine WP.seq (WP.of_syms (wp_addi (imm := oEm + 1) (h := by omega_using [hE]) fun t₆ o₆ e₆ => wp_mov
    fun t₇ o₇ e₇ => wp_addi (imm := oEm + 1) (h := by omega_using [hE]) fun t₈' o₈' e₈' => wp_add fun t₈ o₈ e₈ =>
    wp_sub fun t₉' o₉' e₉' => wp_subi (imm := 1) fun t₉ o₉ e₉ => wp_nil fun y₉ => ?_))
  have k₉ : Only [.s6, .s7, .s8, .s9] t₅' t₉ := (o₆.trans (o₇.trans (o₈'.trans (o₈.trans (o₉'.trans o₉))))).mono
  have b₉ := b₅'.only PF k₉
  refine WP.seq (WP.mono (mgfXorT_ok PF hG hF T hGh hGl hGv (src := 1) (srcLen := H.D) (dst := 1 + H.D)
    (dstLen := kk s - H.D - 1) ⟨by omega_using [hD64], by omega_using [hk2, ek, hD64], .inl (by omega_using []), by omega_using [hk]⟩ b₉ (y₉.trans (y₅'.trans y₅))
    (by rw [o₉.get .s6, o₉'.get .s6, o₈.get .s6, o₈'.get .s6, o₇.get .s6, e₆, b₅'.s0, hE])
    (by rw [o₉.get .s7, o₉'.get .s7, o₈.get .s7, o₈'.get .s7, e₇, o₆.get .a0, g0])
    (by rw [o₉.get .s8, o₉'.get .s8, e₈, e₈', o₈'.get .a0, o₇.get .a0, o₆.get .a0, g0, o₇.get .s5, o₆.get .s5, b₅'.s0,
          hE, Nat.zero_add]; exact off_off _ _ _)
    (by rw [e₉, e₉', o₈.get .s1, o₈'.get .s1, o₇.get .s1, o₆.get .s1, h1 b₅', o₈.get .a0, o₈'.get .a0, o₇.get .a0,
          o₆.get .a0, g0, BitVec.sub_sub, ← BitVec.ofNat_add, sub_k (by omega_using [ek, hk])]; congr 1))
    fun t₁₀ ⟨⟨b₁₀, v₁₀⟩, y₁₀⟩ => k t₁₀ b₁₀ y₁₀ fun x hx => ?_)
  have V4 : view t₄.mem (Sd s) = view t.mem (Sd s) := by rw [k₄.mem]
  have V9 : view t₉.mem (Sd s) = view t₅.mem (Sd s) := by rw [k₉.mem, o₅'.mem]
  rw [V4] at v₅
  rw [V9] at v₁₀
  have kp : ∀ {o}, o < kk s → Proof.RsaOaep.RISCV64.Kp o := fun ho => ⟨by omega_using [hRs, hk2, ek, ho], .inl (by omega_using [hSt, hk2, ek, ho])⟩
  have hsrc : srcB (view t₅.mem (Sd s)) 1 H.D = srcB (mixV (view t.mem (Sd s))
      (Spec.Mgf1.mgf1 Gs (srcB (view t.mem (Sd s)) (1 + H.D) (kk s - H.D - 1)) H.D) 1 H.D) 1 H.D :=
    List.map_congr_left fun i hi => v₅ _ (kp (by have := List.mem_range.mp hi; omega_using [hk, this]))
  rw [v₁₀ x (kp hx), hsrc, mixV, mixV]
  split
  · rw [v₅ x (kp hx)]
  · rw [v₅ x (kp hx)]

end

end VG.Proof.RsaOaep.RISCV64.Dec
