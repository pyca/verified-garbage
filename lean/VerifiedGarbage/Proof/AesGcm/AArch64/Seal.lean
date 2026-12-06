module

import VerifiedGarbage.Proof.AesGcm.AArch64.Cmp
import VerifiedGarbage.Proof.AesGcm.AArch64.Fn
import VerifiedGarbage.Proof.Cmac.Spec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Proof.AesGcm.AArch64.Front
public import VerifiedGarbage.Proof.AesGcm.AArch64.Body
public import VerifiedGarbage.Proof.AesGcm.AArch64.Contract
public import VerifiedGarbage.Proof.AesGcm.AArch64.FinTag
public import VerifiedGarbage.Proof.AesGcm.AArch64.OneEntry
import VerifiedGarbage.Proof.AesGcm.AArch64.StreamInit

/-! ### `AesGcm.AArch64.OneShot`, which this module and modules that import it used -/

section

/-!
# AES-GCM on AArch64: what `seal` and `open` share

Untrusted: everything here is checked by Lean. The layout of a one-shot call
(`oneLay`): the state at `W + 16`, inside `work`; everything the pieces
write is inside `work`, but for the data (`*_work`) and the tag.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.AArch64

open VG VG.AArch64 VG.AArch64.RegUpd VG.Impl.AesGcm.AArch64
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (Block blockAt)

/-- `work`. -/
abbrev workR (Wn : Nat) (W : Addr) : Region := ⟨W, Wn⟩

theorem stW {Wn : Nat} {W : Addr} {d k : Nat} (h : d + k ≤ 80) (hWn : 768 ≤ Wn ∧ Wn ≤ 2560 := by first | with_reducible assumption | decide) :
    Region.Sub ⟨W + BitVec.ofNat 64 16 + BitVec.ofNat 64 d, k⟩ (workR Wn W) := by
  rw [add_ofNat_assoc]; exact Lay.wSub (by omega)

theorem keep_of_sub {Wn : Nat} {rs : List Region} {W : Addr} (hs : ∀ r ∈ rs, Region.Sub r (workR Wn W)) {X : Region}
    (hX : X.Disjoint (workR Wn W)) : ∀ r ∈ rs, X.Disjoint r := fun r hr => hX.sub_right (hs r hr)

theorem entryR_work {Wn : Nat} (W : Addr) (hWn : 768 ≤ Wn ∧ Wn ≤ 2560 := by first | with_reducible assumption | decide) : ∀ r ∈ [entryR W], Region.Sub r (workR Wn W) := by
  intro r hr; simp only [List.mem_singleton] at hr; subst hr; exact Lay.wSub (by omega)

theorem frontFrame_work {Wn : Nat} (W : Addr) (hWn : 768 ≤ Wn ∧ Wn ≤ 2560 := by first | with_reducible assumption | decide) : ∀ r ∈ frontFrame (W + BitVec.ofNat 64 16) W, Region.Sub r (workR Wn W) := by
  intro r hr
  simp only [frontFrame, j0Frame, absFrame, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Lay.wSub (by omega)
  · exact Lay.wSub (by omega)
  · exact Lay.wSub (by omega)
  · exact stW (by decide)
  · exact stW (by decide)
  · exact Lay.wSub (by omega)

theorem finFrame_work {Wn : Nat} (W : Addr) {o : Nat} (ho : o = 0 ∨ o = 112) (hWn : 768 ≤ Wn ∧ Wn ≤ 2560 := by first | with_reducible assumption | decide) :
    ∀ r ∈ finFrame Wn (W + BitVec.ofNat 64 16) W o, Region.Sub r (workR Wn W) := by
  intro r hr
  simp only [finFrame, tFrame, tagFrame, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stW (by decide)
  · exact Lay.wSub (by omega)
  · exact Lay.wSub (by omega)
  · exact Lay.wSub (by omega)
  · exact Lay.wSub (by omega)
  · exact Lay.wSub (by omega)
  · exact Lay.wSub (by omega)

/-- The regions a body writes: in `work`, or the data. -/
theorem bodyFrame_work {Wn : Nat} (W D : Addr) (n : Nat) (hWn : 768 ≤ Wn ∧ Wn ≤ 2560 := by first | with_reducible assumption | decide) :
    ∀ r ∈ bodyFrame Wn (W + BitVec.ofNat 64 16) W D n, Region.Sub r (workR Wn W) ∨ r = ⟨D, n⟩ := by
  intro r hr
  simp only [bodyFrame, tFrame, crFrame, absFrame, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl (stW (by decide))
  · exact .inl (Lay.wSub (by omega))
  · exact .inl (Lay.wSub (by omega))
  · exact .inr rfl
  · exact .inl (stW (by decide))
  · exact .inl (Lay.wSub (by omega))
  · exact .inl (stW (by decide))
  · exact .inl (stW (by decide))
  · exact .inl (Lay.wSub (by omega))

/-- What `oneCore` gives, with `work` the `w`-th of the `n` arguments on the stack. -/
structure OneLay (Wn : Nat) (s : State) (n w : Nat) : Prop where
  lay : Lay Wn (s.gpr .x0) (stackArg s w + BitVec.ofNat 64 16) (stackArg s w)
  perm : Perm Wn (s.gpr .x0) (stackArg s w + BitVec.ofNat 64 16) (stackArg s w) s
  hsp : ∀ i < n, InRegions (s.rd ++ s.wr) (s.sp + BitVec.ofNat 64 (8 * i)) 8
  nonce : (⟨s.gpr .x2, (s.gpr .x3).toNat⟩ : Region).Disjoint (workR Wn (stackArg s w))
  aad : (⟨s.gpr .x4, (s.gpr .x5).toNat⟩ : Region).Disjoint (workR Wn (stackArg s w))
  data : (⟨s.gpr .x6, (s.gpr .x7).toNat⟩ : Region).Disjoint (workR Wn (stackArg s w))
  ctx : (⟨s.gpr .x0, 256⟩ : Region).Disjoint (workR Wn (stackArg s w))
  args : (args s n).Disjoint (workR Wn (stackArg s w))
  nd : (⟨s.gpr .x2, (s.gpr .x3).toNat⟩ : Region).Disjoint ⟨s.gpr .x6, (s.gpr .x7).toNat⟩
  ad : (⟨s.gpr .x4, (s.gpr .x5).toNat⟩ : Region).Disjoint ⟨s.gpr .x6, (s.gpr .x7).toNat⟩
  cd : (⟨s.gpr .x0, 256⟩ : Region).Disjoint ⟨s.gpr .x6, (s.gpr .x7).toNat⟩
  nw : (s.gpr .x2).toNat + (s.gpr .x3).toNat ≤ 2 ^ 64
  aw : (s.gpr .x4).toNat + (s.gpr .x5).toNat ≤ 2 ^ 64
  dw : (s.gpr .x6).toNat + (s.gpr .x7).toNat ≤ 2 ^ 64
  rounds : rounds (s.gpr .x1)
  nonceR : Covers [⟨s.gpr .x2, (s.gpr .x3).toNat⟩] (s.rd ++ s.wr)
  aadR : Covers [⟨s.gpr .x4, (s.gpr .x5).toNat⟩] (s.rd ++ s.wr)
  dataW : Covers [⟨s.gpr .x6, (s.gpr .x7).toNat⟩] s.wr

theorem oneLay {Wn : Nat} {s : State} {n w : Nat} (hs : oneCore (Wn := Wn) n w s) (hWn : 768 ≤ Wn ∧ Wn ≤ 2560 := by first | with_reducible assumption | decide) : OneLay Wn s n w := by
  simp only [oneCore] at hs
  sig_split hs
  rename_i mc mn ma mg md mw dcd dcw dnd dnw dad daw ddw dda dwa wc wn wa wd ww wsp
  have hR := hs
  clear hs
  have sub16 : Region.Sub ⟨stackArg s w + BitVec.ofNat 64 16, 80⟩ (workR Wn (stackArg s w)) := Lay.wSub (by omega)
  refine ⟨⟨hWn, wc, ?_, ww, dcw.sub_right sub16, dcw, ?_, ?_⟩, ⟨covers_mem (List.mem_append_left _ mc),
    covers_off (k := Wn) (covers_of_mem mw) (show 16 + 80 ≤ Wn by omega) (by omega),
    covers_of_mem mw, hWn⟩,
    fun i hi => ?_, dnw, daw, ddw, dcw, dwa.symm, dnd, dad, dcd, wn, wa, wd, hR,
    covers_mem (List.mem_append_left _ mn), covers_mem (List.mem_append_left _ ma), covers_of_mem md⟩
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 16) (by decide), Nat.mod_eq_of_lt (by omega)]
    omega
  · simpa using Offset.disjoint (stackArg s w) (d := 16) (n := 80) (e := 0) (k := 16) (.inr (by decide))
      (by decide) (by decide)
  · have := Offset.disjoint (stackArg s w) (d := 16) (n := 80) (e := 96) (k := Wn - 96) (.inl (by decide))
      (by decide) (by omega)
    exact this
  · refine ⟨args s n, List.mem_append_left _ mg, ?_⟩
    have e : stackArgAddr s 0 = s.sp := by simp only [stackArgAddr, Nat.mul_zero, BitVec.add_zero]
    simp only [args, e]
    exact Offset.contains_base _ (by omega_using [hi]) (by omega_using [wsp, hi])

end VG.Proof.AesGcm.AArch64

end

end

/-!
# AES-GCM on AArch64: the entry and the slots of `W`

Untrusted: everything here is checked by Lean. The entry keeps the stack
argument `tag` at `W + 248` and in `x28` (`entryStash_ok`, `ldr28_ok`);
`finPrep` loads the lengths from their slots (`finPrep_ok`); and the slots
of `W` are apart from `bodyFrame` (`slots_bodyFrame`, `st0_bodyFrame`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.AArch64

open VG VG.AArch64 VG.AArch64.RegUpd VG.Impl.AesGcm.AArch64
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (Block blockAt ghashInput inc32 ctxH ctxCiph gctr)
open VG.Proof.Gcm (Absorbed Ctr xorKs)

theorem slots_bodyFrame {Wn : Nat} {Ctx W D : Addr} {n : Nat} (L : Lay Wn Ctx (W + BitVec.ofNat 64 16) W)
    (hd : (⟨D, n⟩ : Region).Disjoint (workR Wn W)) :
    ∀ r ∈ bodyFrame Wn (W + BitVec.ofNat 64 16) W D n, (⟨W + BitVec.ofNat 64 216, 40⟩ : Region).Disjoint r := by
  obtain hWn := L.hWn
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (L.st_w (by decide) (.inr ⟨by decide, by decide⟩)).symm
      · exact L.w_w (.inr (by decide)) (by decide) (by decide)
      · exact L.w_wn (.inl (by decide)) (by have := L.hWn; omega) (by have := L.hWn; omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (hd.sub_right (Lay.wSub (by have := L.hWn; omega))).symm
      · exact (L.st_w (by decide) (.inr ⟨by decide, by decide⟩)).symm
      · exact L.w_wn (.inl (by decide)) (by have := L.hWn; omega) (by have := L.hWn; omega)
  · exact slots_absFrame L r hr

theorem st0_bodyFrame {Wn : Nat} {Ctx W D : Addr} {n : Nat} (L : Lay Wn Ctx (W + BitVec.ofNat 64 16) W)
    (hd : (⟨D, n⟩ : Region).Disjoint (workR Wn W)) :
    ∀ r ∈ bodyFrame Wn (W + BitVec.ofNat 64 16) W D n, (⟨W + BitVec.ofNat 64 16, 16⟩ : Region).Disjoint r := by
  obtain hWn := L.hWn
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact st0_disj L (by decide) (by decide)
      · exact st0_w L ⟨by decide, by have := L.hWn; omega⟩
      · exact st0_w L ⟨by decide, by have := L.hWn; omega⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (hd.sub_right (Lay.wSub (by have := L.hWn; omega))).symm
      · exact st0_disj L (by decide) (by decide)
      · exact st0_w L ⟨by decide, by have := L.hWn; omega⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact st0_disj L (by decide) (by decide)
    · exact st0_disj L (by decide) (by decide)
    · exact st0_w L ⟨by decide, by have := L.hWn; omega⟩

theorem ofNat_toNat' (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- `finPrep`: the lengths from their slots. -/
theorem finPrep_ok {Wn : Nat} {s : State} {W : Addr} (h19 : s.gpr .x19 = W) (hr : Covers [⟨W, Wn⟩] (s.rd ++ s.wr))
    {al n : Nat} (sL : s.mem.readW (W + BitVec.ofNat 64 224) 64 = BitVec.ofNat 64 al)
    (sN : s.mem.readW (W + BitVec.ofNat 64 240) 64 = BitVec.ofNat 64 n) (hWn : 768 ≤ Wn ∧ Wn ≤ 2560 := by first | with_reducible assumption | decide) :
    WP isa (.block finPrep) s fun s' => s'.gpr .x26 = BitVec.ofNat 64 al ∧ s'.gpr .x27 = BitVec.ofNat 64 n ∧
      Regs [.x26, .x27] s s' := by
  obtain q₁ := in_off hr (show 224 + 8 ≤ Wn by omega) (by omega)
  obtain q₂ := in_off hr (show 240 + 8 ≤ Wn by omega) (by omega)
  refine WP.run ⟨_, by simp only [finPrep]; arun [h19, q₁, q₂], rfl⟩ fun s' hs' => ?_
  subst hs'
  refine ⟨?_, ?_, ⟨by others_tac, rfl, rfl, rfl, rfl⟩⟩
  · simp only [gpr_write, ite_true, ite_false, reduceCtorEq]
    rw [show s.mem.read (W + 224#64) 8 = s.mem.readW (W + BitVec.ofNat 64 224) 64 from rfl, sL]; rfl
  · simp only [gpr_write, ite_true, ite_false, reduceCtorEq]
    rw [show s.mem.read (W + 240#64) 8 = s.mem.readW (W + BitVec.ofNat 64 240) 64 from rfl, sN]; rfl

/-- The load of the slot at `W + 248` into `x28`. -/
theorem ldr28_ok {Wn : Nat} {Ctx W SP : Addr} {V : BitVec 64} {s : State} (he : Env Wn Ctx (W + BitVec.ofNat 64 16) W SP s)
    (sT : s.mem.readW (W + BitVec.ofNat 64 248) 64 = V) :
    WP isa (.block [.ldr .x .x28 .x19 tlO]) s fun s' => s'.gpr .x28 = V ∧ Regs [.x28] s s' := by
  obtain hWn := he.perm.hWn
  obtain q := he.perm.wR (show 248 + 8 ≤ 512 by decide)
  refine WP.run ⟨_, by arun [he.x19, q], rfl⟩ fun s' hs' => ?_
  subst hs'
  refine ⟨?_, ⟨by others_tac, rfl, rfl, rfl, rfl⟩⟩
  simp only [gpr_write, ite_true, ite_false, reduceCtorEq]
  rw [show s.mem.read (W + 248#64) 8 = s.mem.readW (W + BitVec.ofNat 64 248) 64 from rfl, sT]; rfl

/-- `stashArg k`: the stack argument at `sp + k` kept at `W + 248` and in `x28`. -/
theorem stashArg_ok {Wn : Nat} {s : State} {W : Addr} {k : Nat} {V : BitVec 64} (hk : k % 8 = 0 ∧ k < 32768)
    (h19 : s.gpr .x19 = W) (hw : Covers [⟨W, Wn⟩] s.wr)
    (hsp : InRegions (s.rd ++ s.wr) (s.sp + BitVec.ofNat 64 k) 8)
    (hV : s.mem.readW (s.sp + BitVec.ofNat 64 k) 64 = V) (hWn : 768 ≤ Wn ∧ Wn ≤ 2560 := by first | with_reducible assumption | decide) :
    WP isa (.block (stashArg k)) s fun s' =>
      s'.gpr .x28 = V ∧ s'.mem = s.mem.writeW (W + BitVec.ofNat 64 248) V ∧
      Others [.x10, .x28] s s' ∧ s'.sp = s.sp ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  obtain w := in_off hw (show 248 + 8 ≤ Wn by omega) (by omega)
  refine WP.run ⟨_, by simp only [stashArg]; arun [h19, hsp, w, hk], rfl⟩ fun s' hs' => ?_
  subst hs'
  obtain e : s.mem.read (s.sp + BitVec.ofNat 64 k) 8 = V := by rw [← hV]; rfl
  refine ⟨by simp [gpr_write, e], ?_, by others_tac, rfl, rfl, rfl⟩
  simp only [mem_write, Mem.writeW, gpr_write, ite_true, ite_false, reduceCtorEq, BitVec.setWidth_eq, e]

/-- The entry of `seal` and `open`, with `work` at `sp + k`, and the stack argument at `sp + j`
kept at `W + 248` and in `x28`. -/
theorem entryStash_ok {Wn : Nat} {s : State} {Ctx W : Addr} {k j : Nat} {V : BitVec 64} (hk : k % 8 = 0 ∧ k < 32768)
    (hj : j % 8 = 0 ∧ j < 32768) (hW : s.mem.readW (s.sp + BitVec.ofNat 64 k) 64 = W)
    (hspk : InRegions (s.rd ++ s.wr) (s.sp + BitVec.ofNat 64 k) 8)
    (hspj : InRegions (s.rd ++ s.wr) (s.sp + BitVec.ofNat 64 j) 8)
    (hV : s.mem.readW (s.sp + BitVec.ofNat 64 j) 64 = V)
    (hdj : (⟨s.sp + BitVec.ofNat 64 j, 8⟩ : Region).Disjoint (workR Wn W))
    (hCtx : s.gpr .x0 = Ctx) (hperm : Perm Wn Ctx (W + BitVec.ofNat 64 16) W s) :
    WP isa (.block (oneEntry k ++ stashArg j)) s fun s' => Env Wn Ctx (W + BitVec.ofNat 64 16) W s.sp s' ∧
      s'.gpr .x22 = s.gpr .x1 ∧ s'.gpr .x23 = s.gpr .x2 ∧ s'.gpr .x24 = s.gpr .x3 ∧
      s'.gpr .x26 = s.gpr .x3 ∧ s'.gpr .x27 = 0 ∧ s'.gpr .x28 = V ∧
      s'.mem.readW (W + BitVec.ofNat 64 216) 64 = s.gpr .x4 ∧
      s'.mem.readW (W + BitVec.ofNat 64 224) 64 = s.gpr .x5 ∧
      s'.mem.readW (W + BitVec.ofNat 64 232) 64 = s.gpr .x6 ∧
      s'.mem.readW (W + BitVec.ofNat 64 240) 64 = s.gpr .x7 ∧
      s'.mem.readW (W + BitVec.ofNat 64 248) 64 = V ∧
      Frame [entryR W] s.mem s'.mem ∧ SavedAt s'.mem W s ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  obtain hWn := hperm.hWn
  refine WP.block_append (WP.mono (oneEntry_ok hk hW hspk hCtx hperm)
    fun s₁ ⟨he₁, x22₁, x23₁, x24₁, x26₁, x27₁, sl₁, sl₂, sl₃, sl₄, f₁, sv₁, rd₁, wr₁⟩ =>
      WP.mono (stashArg_ok (V := V) hj he₁.x19 he₁.perm.w (by rw [rd₁, wr₁, he₁.sp]; exact hspj)
        (by rw [he₁.sp, f₁.readW (r := ⟨s.sp + BitVec.ofNat 64 j, 8⟩) (Region.contains_self _ _)
          (keep_of_sub (entryR_work W) hdj) (by decide), hV]))
      fun s₂ ⟨x28₂, m₂, og₂, sp₂, rd₂, wr₂⟩ => ?_)
  have so (d : Nat) (hd : d + 8 ≤ 248) : s₂.mem.readW (W + BitVec.ofNat 64 d) 64 =
      s₁.mem.readW (W + BitVec.ofNat 64 d) 64 := by
    rw [m₂, readW_writeW_other _ _ _ (.inl hd) (by omega_arith) (by decide)]
  obtain g₂ : ∀ r ∈ [Reg.x22, .x23, .x24, .x26, .x27], s₂.gpr r = s₁.gpr r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    exact og₂ r (by rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide)
  refine ⟨he₁.keep (fun r hr => og₂ r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> decide)) sp₂ rd₂ wr₂,
    by rw [g₂ .x22 (by simp), x22₁], by rw [g₂ .x23 (by simp), x23₁], by rw [g₂ .x24 (by simp), x24₁],
    by rw [g₂ .x26 (by simp), x26₁], by rw [g₂ .x27 (by simp), x27₁], x28₂,
    by rw [so 216 (by decide), sl₁], by rw [so 224 (by decide), sl₂], by rw [so 232 (by decide), sl₃],
    by rw [so 240 (by decide), sl₄], by rw [m₂, Mem.readW_writeW_self64], ?_, ?_, by rw [rd₂, rd₁],
    by rw [wr₂, wr₁]⟩
  · rw [m₂]; exact f₁.writeW (List.mem_singleton_self _) _ (entry_contains W (by decide) (by decide))
  · rw [m₂]
    exact sv₁.frame (rs := [⟨W + BitVec.ofNat 64 248, 8⟩])
      ((Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)) (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact Offset.disjoint W (.inl (by decide)) (by decide) (by decide))

end VG.Proof.AesGcm.AArch64
