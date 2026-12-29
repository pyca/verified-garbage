module

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Proof.AesCbc.AArch64.Block
public import VerifiedGarbage.Proof.AesXts.AArch64.Unit.Enc
public import VerifiedGarbage.Proof.AesXts.AArch64.Variant
public import VerifiedGarbage.Proof.AesXts.Spec
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubAll
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Spec.Xts.Contract
import VerifiedGarbage.Proof.Modes.Local
import VerifiedGarbage.Proof.Framework.AArch64.Recorded
import VerifiedGarbage.Proof.AesCbc.AArch64.Body
import VerifiedGarbage.Proof.AesEcb.Wipe
import VerifiedGarbage.Proof.AesXts.AArch64.CT
import VerifiedGarbage.Proof.Cmac.Frame
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.AesXts.AArch64.CT
meta import VerifiedGarbage.Proof.AesXts.AArch64.Unit.Enc
meta import VerifiedGarbage.Proof.Framework.RelCTAssoc

/-!
# XTS-AES of data units on AArch64: decryption

`decrypt_wp`: the tweak, and either the call on all the whole blocks or,
for a partial block, the call on all but the last, the tweak of block `M`
(`nextT`), the call on the last whole block from it (`PP`), the swap, and
the call on the last whole block from the tweak of block `M - 1`; then the
epilogue. The data unit is `decWith` of the inverse cipher and the tweak.
-/

@[expose] public section

namespace VG.Proof.AesXts.AArch64.Unit

open VG VG.AArch64 VG.AArch64.RegUpd VG.Impl.AesXts.AArch64Unit
open VG.Proof.AesCbc.AArch64 (modeAArch64)
open VG.Proof.AesXts.Unit (swapMem encWith decWith)
open VG.Spec.Aes (bytesAt)

section
variable {s₀ : State} (hp : UPre s₀)
include hp

/-- Before the call on the last whole block from the tweak of block `M`,
which is at `zO`. -/
structure DecL1 (s₀ s : State) : Prop where
  inv : Inv s₀ s
  pre : XPre s (W s₀) (Zp s₀) (L s₀) (S s₀) 1 (R s₀)
  mem : ∃ m, AllMem false s₀ (M s₀ - 1) m ∧ Frame [⟨Zp s₀, 16⟩] m s.mem ∧
    bytesAt s.mem (Zp s₀) 16 = Spec.Xts.mulAlpha (bytesAt m (Tp s₀) 16)

/-- The memory after the call on the last whole block from the tweak of
block `M`: `PP` there, from the memory `m` after the first `M - 1` blocks. -/
def DecMem (s₀ : State) (m₅ : Mem) : Prop :=
  ∃ m, AllMem false s₀ (M s₀ - 1) m ∧
    bytesAt m₅ (L s₀) 16 = Spec.Xts.block (ciph s₀ false) (Spec.Xts.next (t0 s₀) (M s₀)) (bytesAt m (L s₀) 16) ∧
    bytesAt m₅ (D s₀) (16 * (M s₀ - 1)) = bytesAt m (D s₀) (16 * (M s₀ - 1)) ∧
    bytesAt m₅ (L s₀ + 16) (B s₀) = bytesAt m (L s₀ + 16) (B s₀) ∧
    bytesAt m₅ (Tp s₀) 16 = Spec.Xts.next (t0 s₀) (M s₀ - 1)

/-- After the call on the last whole block from the tweak of block `M`. -/
structure DecL2 (s₀ s : State) : Prop where
  inv : Inv s₀ s
  mem : DecMem s₀ s.mem

/-- The arguments of the call on all but the last whole block. -/
theorem argsHead_wp {s : State} (h : TwPost s₀ s) : WP isa (.block argsHead) s (BlocksReady s₀ (M s₀ - 1)) := by
  have hm := hp.m_pos
  obtain ⟨s₁, run₁, x0₁, x1₁, x2₁, x3₁, x4₁, x5₁, cs₁, sp₁, mem₁, rd₁, wr₁⟩ :=
    argsHead_ok s (by rw [h.inv.x22]; exact hm)
  have h₁ := TwPost.keep hp h cs₁ sp₁ mem₁ rd₁ wr₁
  exact WP.of_runBlock ⟨s₁, run₁, h₁, xpre_blocks hp h₁.inv.rd h₁.inv.wr (N := M s₀ - 1)
    (by rw [len_eq s₀]; omega_using []) (by rw [x0₁, h.inv.x19]) (by rw [x1₁, h.inv.x20, x1_ofNat])
    (by rw [x2₁, h.inv.x24]) (by rw [x3₁, h.inv.x23]) (by rw [x4₁, h.inv.x22]) (by rw [x5₁, h.inv.x24])⟩

/-- The tweak of block `M`, at `zO`, and the arguments of the call on the
last whole block from it. -/
theorem decL1_wp {s₂ : State} (h₂ : AllPost false s₀ (M s₀ - 1) s₂) :
    WP isa (.block (nextT ++ split ++ argsL zO)) s₂ (DecL1 s₀) := by
  have wr₂ : s₂.wr = [dataR s₀, scrR s₀] := by rw [h₂.inv.wr, hp.wr]
  have rdwr₂ : s₂.rd ++ s₂.wr = [schR s₀, tschR s₀, iR s₀, dataR s₀, scrR s₀] := by
    rw [h₂.inv.rd, h₂.inv.wr, hp.rd, hp.wr]; rfl
  obtain ⟨s₃, run₃, g₃, sp₃, f₃, z₃, rd₃, wr₃⟩ := nextT_ok s₂ (T := Tp s₀) (Z := Zp s₀) (by rw [h₂.inv.x24])
    (by rw [h₂.inv.x24, ← Offset.add_add]) (by rw [h₂.inv.x24]) (by rw [h₂.inv.x24, ← Offset.add_add])
    hp.t_z.symm
    (by rw [rdwr₂]; exact in_rw (r := scrR s₀) (by simp) (cS s₀ _ _ (by simp [tO])))
    (by rw [rdwr₂, Offset.add_add]; exact in_rw (r := scrR s₀) (by simp) (cS s₀ _ _ (by simp [tO])))
    (by rw [wr₂]; exact in_rw (r := scrR s₀) (by simp) (cS s₀ _ _ (by simp [zO])))
    (by rw [wr₂, Offset.add_add]; exact in_rw (r := scrR s₀) (by simp) (cS s₀ _ _ (by simp [zO])))
  have inv₃ : Inv s₀ s₃ := Inv.step hp h₂.inv (rs := [⟨Zp s₀, 16⟩]) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact .inr z_sub) f₃
    (fun r hr => by
      simp only [pinned, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact g₃ _ (by decide) (by decide) (by decide) (by decide) (by decide)) sp₃ rd₃ wr₃
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.of_runBlock ⟨s₃, run₃, ?_⟩
  rw [WP.block_append_iff]
  refine split_wp inv₃ fun s₄ x9₄ _ g₄ sp₄ mem₄ rd₄ wr₄ => ?_
  obtain ⟨s₆, run₆, x0₆, x1₆, x2₆, x3₆, x4₆, x5₆, cs₆, sp₆, mem₆, rd₆, wr₆⟩ :=
    argsL_ok s₄ (o := zO) (by decide)
  refine WP.of_runBlock ⟨s₆, run₆, ?_⟩
  have inv₄ : Inv s₀ s₄ := Inv.step hp inv₃ (rs := []) (fun _ h => by simp at h)
    (by rw [mem₄]; exact Frame.refl _ _) (keep_x9x10 g₄) sp₄ rd₄ wr₄
  have inv₆ : Inv s₀ s₆ := Inv.step hp inv₄ (rs := []) (fun _ h => by simp at h)
    (by rw [mem₆]; exact Frame.refl _ _) (fun r hr => cs₆ r (pinned_pres r hr).1) sp₆ rd₆ wr₆
  have m₆ : s₆.mem = s₃.mem := by rw [mem₆, mem₄]
  refine ⟨inv₆, xpre_last hp inv₆.rd inv₆.wr (.inr rfl) (by rw [x0₆, inv₄.x19])
    (by rw [x1₆, inv₄.x20, x1_ofNat]) (by rw [x2₆, inv₄.x24]) (by rw [x3₆]; exact last_of hp inv₄.x23 x9₄) x4₆
    (by rw [x5₆, inv₄.x24]),
    ⟨s₂.mem, h₂.mem, by rw [m₆]; exact f₃, by rw [m₆]; exact z₃⟩⟩

/-- The call on the last whole block from the tweak of block `M`. -/
theorem decL2_wp {f : Impl.Aes.AArch64.Blocks} (ok : XtsOk false f.code) (nf : f.code.noFrames = true)
    {s : State} (h : DecL1 s₀ s) :
    WP isa (.call f.name f.code) s (DecL2 s₀) := by
  have hm := hp.m_pos
  have hb : B s₀ < 16 := Nat.mod_lt _ (by decide)
  obtain ⟨m, ⟨hout, htw, hfr⟩, f₃, z₃⟩ := h.mem
  refine WP.mono (xts_call false ok nf h.pre) fun s₇ c₇ => ?_
  have tL : Region.Sub ⟨Tp s₀, 16⟩ (scrR s₀) := sub_trans t_sub s_sub
  have zL : Region.Sub ⟨Zp s₀, 16⟩ (scrR s₀) := sub_trans z_sub s_sub
  have eW := hp.sched_frame h.inv.frame (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> simp)
  refine ⟨Inv.call hp h.inv z_sub (.inl hp.l_sub) c₇, m, ⟨hout, htw, hfr⟩, ?_, ?_, ?_, ?_⟩
  · rw [Proof.AesXts.Unit.crypt_one_of c₇.out, eW, z₃, htw, ← Proof.AesXts.next_succ,
      Nat.sub_add_cancel hm,
      Proof.Cmac.bytesAt_frame f₃ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact (hp.data_scr.sub_left hp.l_sub).sub_right zL) (by decide)]
  · rw [call_keeps hp (X := ⟨D s₀, 16 * (M s₀ - 1)⟩) (blocks_sub (by omega_using [])) hp.hd_l zL c₇
      (by dsimp only; have := hp.wrapD; omega_using [this])]
    exact Proof.Cmac.bytesAt_frame f₃ (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (hp.data_scr.sub_left (blocks_sub (by omega_using []))).sub_right zL) (by dsimp only; have := hp.wrapD; omega_using [this])
  · rw [call_keeps hp (X := ⟨L s₀ + 16, B s₀⟩) hp.tl_sub tl_l zL c₇ (by dsimp only; omega_using [hb])]
    exact Proof.Cmac.bytesAt_frame f₃ (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (hp.data_scr.sub_left hp.tl_sub).sub_right zL) (by dsimp only; omega_using [hb])
  · rw [Proof.Cmac.bytesAt_frame c₇.frame (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact hp.t_z
        · exact (hp.data_scr.symm.sub_left tL).sub_right hp.l_sub
        · exact hp.t_wk) (by decide),
      Proof.Cmac.bytesAt_frame f₃ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact hp.t_z) (by decide), htw]

/-- The call on the last whole block from the tweak of block `M - 1`, and
the data unit's plaintext. -/
theorem decLast_wp {f : Impl.Aes.AArch64.Blocks} (ok : XtsOk false f.code) (nf : f.code.noFrames = true)
    {s : State} {m₅ : Mem} (h : LastReady tO s₀ s m₅) (hm₅ : DecMem s₀ m₅) (hB : B s₀ ≠ 0) :
    WP isa (.call f.name f.code) s (Fin false s₀) := by
  have hb : B s₀ < 16 := Nat.mod_lt _ (by decide)
  have hm := hp.m_pos
  obtain ⟨m, ⟨hout, htw, hfr⟩, h5L, h5H, h5T, tw₅⟩ := hm₅
  refine WP.mono (xts_call false ok nf h.pre) fun s₁₂ c₁₂ => ?_
  refine ⟨Inv.call hp h.inv t_sub (.inl hp.l_sub) c₁₂, ?_⟩
  have sw := Proof.AesXts.Unit.swapMem_frame m₅ (L s₀) (B s₀)
  have tL : Region.Sub ⟨Tp s₀, 16⟩ (scrR s₀) := sub_trans t_sub s_sub
  have eW' := hp.sched_frame h.inv.frame (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> simp)
  rw [len_eq s₀]
  refine Proof.AesXts.Unit.dec_steal (m₃ := m) (m₅ := m₅) hm (Nat.pos_of_ne_zero hB) hb hout
    ⟨?_, ?_⟩ ⟨h5L, h5H, h5T⟩ ⟨?_, ?_, ?_⟩
  · exact Proof.Cmac.bytesAt_frame hfr (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hp.l_hd
      · exact hp.data_scr.sub_left hp.l_sub) (by decide)
  · exact Proof.Cmac.bytesAt_frame hfr (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hp.hd_tl.symm
      · exact hp.data_scr.sub_left hp.tl_sub) (by omega_using [hb])
  · rw [Proof.AesXts.Unit.crypt_one_of c₁₂.out, eW', h.mem,
      Proof.Cmac.bytesAt_frame sw (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact (hp.data_scr.symm.sub_left tL).sub_right hp.lb_sub) (by decide), tw₅]
  · rw [call_keeps hp (X := ⟨D s₀, 16 * (M s₀ - 1)⟩) (blocks_sub (by omega_using [])) hp.hd_l tL c₁₂
      (by dsimp only; have := hp.wrapD; omega_using [this]), h.mem]
    exact Proof.Cmac.bytesAt_frame sw (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact hp.hd_lb) (by dsimp only; have := hp.wrapD; omega_using [this])
  · rw [call_keeps hp (X := ⟨L s₀ + 16, B s₀⟩) hp.tl_sub tl_l tL c₁₂ (by dsimp only; omega_using [hb]), h.mem]

/-- Before the call on the last whole block from the tweak of block `M - 1`:
`Pₘ` and `CC` swapped into place. -/
def DecL3 (s₀ s : State) : Prop := ∃ m₅, DecMem s₀ m₅ ∧ LastReady tO s₀ s m₅

/-- The swap, after the call from the tweak of block `M`. -/
theorem decL3_wp {s : State} (h : DecL2 s₀ s) (hB : B s₀ ≠ 0) :
    WP isa (.seq (.seq (.block (split ++ lastAddr)) swap) (.block (argsL tO))) s (DecL3 s₀) := by
  refine WP.assoc' (WP.seq ?_)
  rw [WP.block_append_iff]
  refine split_wp h.inv fun s₈ x9₈ x10₈ g₈ sp₈ mem₈ rd₈ wr₈ => ?_
  have inv₈ : Inv s₀ s₈ := Inv.step hp h.inv (rs := []) (fun _ h => by simp at h)
    (by rw [mem₈]; exact Frame.refl _ _) (keep_x9x10 g₈) sp₈ rd₈ wr₈
  refine lastAddr_wp hp inv₈ x9₈ fun s₉ x11₉ g₉ sp₉ mem₉ rd₉ wr₉ => ?_
  have inv₉ : Inv s₀ s₉ := Inv.step hp inv₈ (rs := []) (fun _ h => by simp at h)
    (by rw [mem₉]; exact Frame.refl _ _) (keep_x11 g₉) sp₉ rd₉ wr₉
  exact WP.mono (steal_wp hp (.inl rfl) inv₉ (by rw [g₉ _ (by decide), x9₈])
    (by rw [g₉ _ (by decide), x10₈]) x11₉ hB) fun _ h₂ => ⟨_, by rw [mem₉, mem₈]; exact h.mem, h₂⟩

/-- The steal of decryption, after the tweak. -/
theorem decSteal_wp {f : Impl.Aes.AArch64.Blocks} (ok : XtsOk false f.code) (nf : f.code.noFrames = true)
    {s : State} (h : TwPost s₀ s) (hB : B s₀ ≠ 0) :
    WP isa (decSteal f) s (Fin false s₀) := by
  refine WP.seq (WP.mono (argsHead_wp hp h) fun s₁ h₁ => ?_)
  refine WP.seq (WP.mono (blocks_call hp false ok nf (by rw [len_eq s₀]; omega_using []) h₁.tw h₁.pre) fun s₂ h₂ => ?_)
  refine WP.seq (WP.mono (decL1_wp hp h₂) fun s₃ h₃ => ?_)
  refine WP.seq (WP.mono (decL2_wp hp ok nf h₃) fun s₄ h₄ => ?_)
  exact WP.assoc (WP.assoc (WP.seq (WP.mono (decL3_wp hp h₄ hB) fun _ ⟨_, hm, h'⟩ => decLast_wp hp ok nf h' hm hB)))

theorem split_tw_wp {s : State} (h : TwPost s₀ s) :
    WP isa (.block split) s fun s' => TwPost s₀ s' ∧ s'.gpr .x10 = BitVec.ofNat 64 (B s₀) :=
  split_wp h.inv fun _ _ x10₂ g₂ sp₂ mem₂ rd₂ wr₂ =>
    ⟨TwPost.keep hp h (fun r hr => g₂ r (preserved_ne r hr).2.2.2.2.2.2 (by
      simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
      sp₂ mem₂ rd₂ wr₂, x10₂⟩

theorem decrypt_wp {e d : Impl.Aes.AArch64.Blocks} (okE : XtsOk true e.code) (nfE : e.code.noFrames = true)
    (okD : XtsOk false d.code) (nfD : d.code.noFrames = true) :
    WP isa (Impl.AesXts.AArch64Unit.decrypt e d) s₀ fun s' => GprAbi s₀ s' ∧ (unitAArch64 false).post s₀ s' := by
  refine WP.seq (WP.mono (tweak_wp hp okE nfE) fun s₁ h₁ => ?_)
  refine WP.seq (WP.mono (split_tw_wp hp h₁) fun s₂ ⟨h₂, x10₂⟩ => ?_)
  refine WP.seq (WP.mono (WP.ite (decide (B s₀ = 0)) (eval_b x10₂) (fun hb => ?_)
    (fun hb => decSteal_wp hp okD nfD h₂ (by simpa using hb))) fun s₅ h₅ => ?_)
  · refine WP.seq (WP.mono (argsAll_wp hp h₂) fun s₃ h₃ => ?_)
    exact WP.mono (blocks_call hp false okD nfD (by rw [len_eq s₀]; omega_using []) h₃.tw h₃.pre)
      fun s₄ h₄ => whole_fin h₄ (by simpa using hb)
  · exact WP.mono (fin_wp hp h₅.inv) fun s' ⟨g, m⟩ => ⟨g, unit_post hp (by rw [m]; exact h₅.data)⟩

end

end VG.Proof.AesXts.AArch64.Unit

end

/-!
# XTS-AES of data units on AArch64: constant time

Two runs from states that agree on the public arguments are related piece by
piece (`RelCT`), from the correctness proof's states between the pieces: the
taint analysis covers the code between the calls (the swap's loop with
them), from the registers the states pin to public values (`Inv.agree`),
each call is constant time by its callee's proof (`xcall_rel`), and the one
branch, on whether there is a partial block, agrees in both runs.
-/

@[expose] public section

namespace VG.Proof.AesXts.AArch64.Unit

open VG VG.AArch64 VG.Impl.AesXts.AArch64Unit
open VG.Proof.AesCbc.AArch64 (modeAArch64)
open VG.Proof.AesXts.AArch64 (taint_rel)

/-- A call of a whole-block function, with the same arguments in both runs,
and what each run leaves. -/
theorem xcall_rel (enc : Bool) {n : String} {c : Prog isa} (ok : XtsOk enc c)
    (ct : ConstantTime isa (modeAArch64 (AesXts.xtsMode enc)).pre (modeAArch64 (AesXts.xtsMode enc)).pub c)
    {P : State → State → Prop} {F₁ F₂ : State → Prop}
    (hx : ∀ s₁ s₂, P s₁ s₂ → ∃ W T D S : Addr, ∃ N R : Nat,
      XPre s₁ W T D S N R ∧ XPre s₂ W T D S N R ∧ s₁.sp = s₂.sp)
    (hw : ∀ s₁ s₂, P s₁ s₂ → WP isa (.call n c) s₁ F₁ ∧ WP isa (.call n c) s₂ F₂) :
    RelCT isa P (.call n c) fun s₁ s₂ => F₁ s₁ ∧ F₂ s₂ :=
  ((xts_rel enc ok ct hx).wp hw).mono (fun _ _ h => h) fun _ _ h => h.2

/-- The registers the states pin to public values. -/
abbrev pubRegs : List Reg := [.x19, .x20, .x22, .x23, .x24]

section
variable {s₀ s₀' : State} (hq : unitPub s₀ s₀')
include hq

theorem pub_W : W s₀ = W s₀' := hq.1
theorem pub_K : K s₀ = K s₀' := hq.2.1
theorem pub_x2 : s₀.gpr .x2 = s₀'.gpr .x2 := hq.2.2.1
theorem pub_R : R s₀ = R s₀' := by rw [R, R, pub_x2 hq]
theorem pub_D : D s₀ = D s₀' := hq.2.2.2.2.1
theorem pub_x5 : s₀.gpr .x5 = s₀'.gpr .x5 := hq.2.2.2.2.2.1
theorem pub_S : S s₀ = S s₀' := hq.2.2.2.2.2.2.1
theorem pub_sp : s₀.sp = s₀'.sp := hq.2.2.2.2.2.2.2
theorem pub_M : M s₀ = M s₀' := by rw [M, M, Len, Len, pub_x5 hq]
theorem pub_B : B s₀ = B s₀' := by rw [B, B, Len, Len, pub_x5 hq]
theorem pub_L : L s₀ = L s₀' := by rw [L, L, pub_D hq, pub_M hq]
theorem pub_Tp : Tp s₀ = Tp s₀' := by simp only [Tp, pub_S hq]
theorem pub_Zp : Zp s₀ = Zp s₀' := by simp only [Zp, pub_S hq]

theorem Inv.agree {s₁ s₂ : State} (h₁ : Inv s₀ s₁) (h₂ : Inv s₀' s₂) : ∀ r ∈ pubRegs, s₁.gpr r = s₂.gpr r := by
  intro r hr
  simp only [pubRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · rw [h₁.x19, h₂.x19, pub_W hq]
  · rw [h₁.x20, h₂.x20, pub_x2 hq]
  · rw [h₁.x22, h₂.x22, pub_x5 hq]
  · rw [h₁.x23, h₂.x23, pub_D hq]
  · rw [h₁.x24, h₂.x24, pub_S hq]

theorem Inv.sp_eq {s₁ s₂ : State} (h₁ : Inv s₀ s₁) (h₂ : Inv s₀' s₂) : s₁.sp = s₂.sp := by
  rw [h₁.sp, h₂.sp, pub_sp hq]

omit hq in
/-- Agreement on the public registers and more. -/
theorem agree_cons {s₁ s₂ : State} {rs : List Reg} (h : ∀ r ∈ pubRegs, s₁.gpr r = s₂.gpr r)
    (h' : ∀ r ∈ rs, s₁.gpr r = s₂.gpr r) : ∀ r ∈ rs ++ pubRegs, s₁.gpr r = s₂.gpr r := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact h' r hr
  · exact h r hr

end

/-! ## Taint checks -/

theorem pro_taint : ∃ h, (taint.check (Taint.ofRegs [.x0, .x1, .x2, .x3, .x4, .x5, .x6])
    (.block pro) h).isSome = true := ⟨_, by taint_decide⟩

theorem argsAll_taint : ∃ h, (taint.check (Taint.ofRegs pubRegs) (.block argsAll) h).isSome = true :=
  ⟨_, by taint_decide⟩

theorem argsHead_taint : ∃ h, (taint.check (Taint.ofRegs pubRegs) (.block argsHead) h).isSome = true :=
  ⟨_, by taint_decide⟩

theorem split_taint : ∃ h, (taint.check (Taint.ofRegs pubRegs) (.block split) h).isSome = true :=
  ⟨_, by taint_decide⟩

theorem encLast_taint : ∃ h, (taint.check (Taint.ofRegs (([.x9, .x10] : List Reg) ++ pubRegs))
    (.seq (.seq (.block lastAddr) swap) (.block (argsL tO))) h).isSome = true := ⟨_, by taint_decide⟩

theorem decL1_taint : ∃ h, (taint.check (Taint.ofRegs pubRegs)
    (.block (nextT ++ split ++ argsL zO)) h).isSome = true := ⟨_, by taint_decide⟩

theorem decL3_taint : ∃ h, (taint.check (Taint.ofRegs pubRegs)
    (.seq (.seq (.block (split ++ lastAddr)) swap) (.block (argsL tO))) h).isSome = true := ⟨_, by taint_decide⟩

theorem restore_taint : ∃ h, (taint.check (Taint.ofRegs [.x24]) (.block restore) h).isSome = true :=
  ⟨_, by taint_decide⟩

/-! ## The two runs -/

section
variable {s₀ s₀' : State} (hp : UPre s₀) (hp' : UPre s₀') (hq : unitPub s₀ s₀')
include hp hp' hq

theorem tweak_rel {f : Impl.Aes.AArch64.Blocks} (ok : XtsOk true f.code) (nf : f.code.noFrames = true)
    (ct : ConstantTime isa (modeAArch64 (AesXts.xtsMode true)).pre (modeAArch64 (AesXts.xtsMode true)).pub f.code) :
    RelCT isa (fun a b => a = s₀ ∧ b = s₀') (tweak f) fun a b => TwPost s₀ a ∧ TwPost s₀' b := by
  have p := taint_rel [.x0, .x1, .x2, .x3, .x4, .x5, .x6] pro_taint (P := fun a b => a = s₀ ∧ b = s₀')
    (fun a b h => by obtain ⟨rfl, rfl⟩ := h; exact pub_sp hq)
    (fun a b h r hr => by
      obtain ⟨rfl, rfl⟩ := h
      have hq' := hq
      obtain ⟨h0, h1, h2, h3, h4, h5, h6, _⟩ := hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals with_reducible assumption)
    (F₁ := ProPost s₀) (F₂ := ProPost s₀') fun a b h => by
      obtain ⟨rfl, rfl⟩ := h; exact ⟨pro_wp hp, pro_wp hp'⟩
  have c := xcall_rel true ok ct (n := f.name) (P := fun a b => ProPost s₀ a ∧ ProPost s₀' b)
    (fun a b h => ⟨_, _, _, _, _, _, h.1.pre, by
      rw [pub_K hq, pub_Zp hq, pub_Tp hq, pub_S hq, pub_R hq]; exact h.2.pre, Inv.sp_eq hq h.1.inv h.2.inv⟩)
    (F₁ := TwPost s₀) (F₂ := TwPost s₀')
    (fun a b h => ⟨tcall_wp hp ok nf h.1, tcall_wp hp' ok nf h.2⟩)
  exact p.seq c

theorem blocks_rel (enc : Bool) {n : String} {c : Prog isa} (ok : XtsOk enc c)
    (ct : ConstantTime isa (modeAArch64 (AesXts.xtsMode enc)).pre (modeAArch64 (AesXts.xtsMode enc)).pub c)
    (nf : c.noFrames = true) {N N' : Nat} (hN : 16 * N ≤ Len s₀) (hN' : 16 * N' ≤ Len s₀')
    (hNN : N = N') :
    RelCT isa (fun a b => BlocksReady s₀ N a ∧ BlocksReady s₀' N' b) (.call n c)
      fun a b => AllPost enc s₀ N a ∧ AllPost enc s₀' N' b :=
  xcall_rel enc ok ct
    (fun a b h => ⟨_, _, _, _, _, _, h.1.pre, by
      rw [pub_W hq, pub_Tp hq, pub_D hq, pub_S hq, hNN, pub_R hq]; exact h.2.pre,
      Inv.sp_eq hq h.1.tw.inv h.2.tw.inv⟩)
    fun a b h => ⟨blocks_call hp enc ok nf hN h.1.tw h.1.pre, blocks_call hp' enc ok nf hN' h.2.tw h.2.pre⟩

theorem restore_rel {enc : Bool} :
    RelCT isa (fun a b => Fin enc s₀ a ∧ Fin enc s₀' b) (.block restore) fun _ _ => True :=
  (taint_rel [.x24] restore_taint (P := fun a b => Fin enc s₀ a ∧ Fin enc s₀' b)
    (fun a b h => Inv.sp_eq hq h.1.inv h.2.inv)
    (fun a b h r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [h.1.inv.x24, h.2.inv.x24, pub_S hq])
    (F₁ := fun _ => True) (F₂ := fun _ => True)
    fun a b h => ⟨WP.mono (fin_wp hp h.1.inv) fun _ _ => trivial, WP.mono (fin_wp hp' h.2.inv) fun _ _ => trivial⟩).mono
    (fun _ _ h => h) fun _ _ _ => trivial

omit hp hp' in
theorem eval_eq {s₁ s₂ : State} (h₁ : s₁.gpr .x10 = BitVec.ofNat 64 (B s₀))
    (h₂ : s₂.gpr .x10 = BitVec.ofNat 64 (B s₀')) : isa.eval (.zero .x .x10) s₁ = isa.eval (.zero .x .x10) s₂ := by
  rw [eval_b h₁, eval_b h₂, pub_B hq]

theorem encrypt_rel {f : Impl.Aes.AArch64.Blocks} (ok : XtsOk true f.code) (nf : f.code.noFrames = true)
    (ct : ConstantTime isa (modeAArch64 (AesXts.xtsMode true)).pre (modeAArch64 (AesXts.xtsMode true)).pub f.code) :
    RelCT isa (fun a b => a = s₀ ∧ b = s₀') (Impl.AesXts.AArch64Unit.encrypt f) fun _ _ => True := by
  have hM := pub_M hq
  have t := tweak_rel hp hp' hq ok nf ct
  have a := taint_rel pubRegs argsAll_taint (P := fun a b => TwPost s₀ a ∧ TwPost s₀' b)
    (fun a b h => Inv.sp_eq hq h.1.inv h.2.inv)
    (fun a b h => Inv.agree hq h.1.inv h.2.inv) (F₁ := BlocksReady s₀ (M s₀)) (F₂ := BlocksReady s₀' (M s₀'))
    fun a b h => ⟨argsAll_wp hp h.1, argsAll_wp hp' h.2⟩
  have c := blocks_rel hp hp' hq true ok ct nf (by rw [len_eq s₀]; omega_using []) (by rw [len_eq s₀']; omega_using []) hM
    (n := f.name)
  have sp := taint_rel pubRegs split_taint (P := fun a b => AllPost true s₀ (M s₀) a ∧ AllPost true s₀' (M s₀') b)
    (fun a b h => Inv.sp_eq hq h.1.inv h.2.inv)
    (fun a b h => Inv.agree hq h.1.inv h.2.inv) (F₁ := SplitPost true s₀ (M s₀))
    (F₂ := SplitPost true s₀' (M s₀')) fun a b h => ⟨splitAll_wp hp h.1, splitAll_wp hp' h.2⟩
  have br : RelCT isa (fun a b => SplitPost true s₀ (M s₀) a ∧ SplitPost true s₀' (M s₀') b)
      (.ite (.zero .x .x10) (.block []) (encSteal f)) fun a b => Fin true s₀ a ∧ Fin true s₀' b := by
    refine RelCT.ite (fun a b h => eval_eq hq h.1.x10 h.2.x10) ?_ ?_
    · refine RelCT.block_nil fun a b h => ?_
      have hb : B s₀ = 0 := by
        have := h.2; rw [eval_b h.1.1.x10] at this; simpa using this
      exact ⟨whole_fin h.1.1.all hb, whole_fin h.1.2.all (by rw [← pub_B hq]; exact hb)⟩
    · refine (RelCT.exists_ (P := fun (_ : B s₀ ≠ 0) a b =>
          SplitPost true s₀ (M s₀) a ∧ SplitPost true s₀' (M s₀') b) fun hB => ?_).mono
        (fun a b h => ⟨by have := h.2; rw [eval_b h.1.1.x10] at this; simpa using this, h.1⟩)
        fun _ _ h => h
      have hB' : B s₀' ≠ 0 := by rw [← pub_B hq]; exact hB
      refine RelCT.assoc (RelCT.assoc ?_)
      have l := taint_rel ([.x9, .x10] ++ pubRegs) encLast_taint
        (P := fun a b => SplitPost true s₀ (M s₀) a ∧ SplitPost true s₀' (M s₀') b)
        (fun a b h => Inv.sp_eq hq h.1.all.inv h.2.all.inv)
        (fun a b h => agree_cons (Inv.agree hq h.1.all.inv h.2.all.inv) fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · rw [h.1.x9, h.2.x9, hM]
          · rw [h.1.x10, h.2.x10, pub_B hq])
        (F₁ := EncLast s₀) (F₂ := EncLast s₀') fun a b h => ⟨encLast_wp hp h.1 hB, encLast_wp hp' h.2 hB'⟩
      have c := xcall_rel true ok ct (n := f.name) (P := fun a b => EncLast s₀ a ∧ EncLast s₀' b)
        (fun a b h => ⟨_, _, _, _, _, _, h.1.choose_spec.2.pre, by
          rw [pub_W hq, pub_L hq, pub_S hq, pub_R hq]; exact h.2.choose_spec.2.pre,
          Inv.sp_eq hq h.1.choose_spec.2.inv h.2.choose_spec.2.inv⟩)
        (F₁ := Fin true s₀) (F₂ := Fin true s₀')
        fun a b h => ⟨encLastCall_wp hp ok nf h.1.choose_spec.2 h.1.choose_spec.1 hB,
          encLastCall_wp hp' ok nf h.2.choose_spec.2 h.2.choose_spec.1 hB'⟩
      exact l.seq c
  exact t.seq (a.seq (c.seq (sp.seq (br.seq (restore_rel hp hp' hq)))))

theorem decrypt_rel {e d : Impl.Aes.AArch64.Blocks} (okE : XtsOk true e.code) (nfE : e.code.noFrames = true)
    (ctE : ConstantTime isa (modeAArch64 (AesXts.xtsMode true)).pre (modeAArch64 (AesXts.xtsMode true)).pub e.code)
    (okD : XtsOk false d.code) (nfD : d.code.noFrames = true)
    (ctD : ConstantTime isa (modeAArch64 (AesXts.xtsMode false)).pre (modeAArch64 (AesXts.xtsMode false)).pub
      d.code) :
    RelCT isa (fun a b => a = s₀ ∧ b = s₀') (Impl.AesXts.AArch64Unit.decrypt e d) fun _ _ => True := by
  have hM := pub_M hq
  have t := tweak_rel hp hp' hq okE nfE ctE
  have sp := taint_rel pubRegs split_taint (P := fun a b => TwPost s₀ a ∧ TwPost s₀' b)
    (fun a b h => Inv.sp_eq hq h.1.inv h.2.inv)
    (fun a b h => Inv.agree hq h.1.inv h.2.inv)
    (F₁ := fun s => TwPost s₀ s ∧ s.gpr .x10 = BitVec.ofNat 64 (B s₀))
    (F₂ := fun s => TwPost s₀' s ∧ s.gpr .x10 = BitVec.ofNat 64 (B s₀'))
    fun a b h => ⟨split_tw_wp hp h.1, split_tw_wp hp' h.2⟩
  have br : RelCT isa (fun a b => (TwPost s₀ a ∧ a.gpr .x10 = BitVec.ofNat 64 (B s₀)) ∧
      (TwPost s₀' b ∧ b.gpr .x10 = BitVec.ofNat 64 (B s₀')))
      (.ite (.zero .x .x10) (.seq (.block argsAll) (.call d.name d.code)) (decSteal d))
      fun a b => Fin false s₀ a ∧ Fin false s₀' b := by
    refine RelCT.ite (fun a b h => eval_eq hq h.1.2 h.2.2) ?_ ?_
    · refine (RelCT.exists_ (P := fun (_ : B s₀ = 0) a b => TwPost s₀ a ∧ TwPost s₀' b) fun hb => ?_).mono
        (fun a b h => ⟨by have := h.2; rw [eval_b h.1.1.2] at this; simpa using this,
          h.1.1.1, h.1.2.1⟩) fun _ _ h => h
      have hb' : B s₀' = 0 := by rw [← pub_B hq]; exact hb
      have a := taint_rel pubRegs argsAll_taint (P := fun a b => TwPost s₀ a ∧ TwPost s₀' b)
        (fun a b h => Inv.sp_eq hq h.1.inv h.2.inv)
        (fun a b h => Inv.agree hq h.1.inv h.2.inv) (F₁ := BlocksReady s₀ (M s₀))
        (F₂ := BlocksReady s₀' (M s₀')) fun a b h => ⟨argsAll_wp hp h.1, argsAll_wp hp' h.2⟩
      have c := blocks_rel hp hp' hq false okD ctD nfD (by rw [len_eq s₀]; omega_using [])
        (by rw [len_eq s₀']; omega_using []) hM (n := d.name)
      exact a.seq (c.mono (fun _ _ h => h) fun _ _ h => ⟨whole_fin h.1 hb, whole_fin h.2 hb'⟩)
    · refine (RelCT.exists_ (P := fun (_ : B s₀ ≠ 0) a b => TwPost s₀ a ∧ TwPost s₀' b) fun hB => ?_).mono
        (fun a b h => ⟨by have := h.2; rw [eval_b h.1.1.2] at this; simpa using this,
          h.1.1.1, h.1.2.1⟩) fun _ _ h => h
      have hB' : B s₀' ≠ 0 := by rw [← pub_B hq]; exact hB
      have a := taint_rel pubRegs argsHead_taint (P := fun a b => TwPost s₀ a ∧ TwPost s₀' b)
        (fun a b h => Inv.sp_eq hq h.1.inv h.2.inv)
        (fun a b h => Inv.agree hq h.1.inv h.2.inv) (F₁ := BlocksReady s₀ (M s₀ - 1))
        (F₂ := BlocksReady s₀' (M s₀' - 1)) fun a b h => ⟨argsHead_wp hp h.1, argsHead_wp hp' h.2⟩
      have c₁ := blocks_rel hp hp' hq false okD ctD nfD (N := M s₀ - 1)
        (N' := M s₀' - 1) (by rw [len_eq s₀]; omega_using []) (by rw [len_eq s₀']; omega_using []) (by rw [hM]) (n := d.name)
      have l₁ := taint_rel pubRegs decL1_taint
        (P := fun a b => AllPost false s₀ (M s₀ - 1) a ∧ AllPost false s₀' (M s₀' - 1) b)
        (fun a b h => Inv.sp_eq hq h.1.inv h.2.inv)
        (fun a b h => Inv.agree hq h.1.inv h.2.inv) (F₁ := DecL1 s₀) (F₂ := DecL1 s₀')
        fun a b h => ⟨decL1_wp hp h.1, decL1_wp hp' h.2⟩
      have c₂ := xcall_rel false okD ctD (n := d.name) (P := fun a b => DecL1 s₀ a ∧ DecL1 s₀' b)
        (fun a b h => ⟨_, _, _, _, _, _, h.1.pre, by
          rw [pub_W hq, pub_Zp hq, pub_L hq, pub_S hq, pub_R hq]; exact h.2.pre,
          Inv.sp_eq hq h.1.inv h.2.inv⟩)
        (F₁ := DecL2 s₀) (F₂ := DecL2 s₀') fun a b h => ⟨decL2_wp hp okD nfD h.1, decL2_wp hp' okD nfD h.2⟩
      have l₃ := taint_rel pubRegs decL3_taint (P := fun a b => DecL2 s₀ a ∧ DecL2 s₀' b)
        (fun a b h => Inv.sp_eq hq h.1.inv h.2.inv)
        (fun a b h => Inv.agree hq h.1.inv h.2.inv) (F₁ := DecL3 s₀) (F₂ := DecL3 s₀')
        fun a b h => ⟨decL3_wp hp h.1 hB, decL3_wp hp' h.2 hB'⟩
      have c₃ := xcall_rel false okD ctD (n := d.name) (P := fun a b => DecL3 s₀ a ∧ DecL3 s₀' b)
        (fun a b h => ⟨_, _, _, _, _, _, h.1.choose_spec.2.pre, by
          rw [pub_W hq, pub_L hq, pub_S hq, pub_R hq]; exact h.2.choose_spec.2.pre,
          Inv.sp_eq hq h.1.choose_spec.2.inv h.2.choose_spec.2.inv⟩)
        (F₁ := Fin false s₀) (F₂ := Fin false s₀')
        fun a b h => ⟨decLast_wp hp okD nfD h.1.choose_spec.2 h.1.choose_spec.1 hB,
          decLast_wp hp' okD nfD h.2.choose_spec.2 h.2.choose_spec.1 hB'⟩
      exact a.seq (c₁.seq (l₁.seq (c₂.seq (RelCT.assoc (RelCT.assoc (l₃.seq c₃))))))
  exact t.seq (sp.seq (br.seq (restore_rel hp hp' hq)))

end

theorem encrypt_ct {f : Impl.Aes.AArch64.Blocks} (ok : XtsOk true f.code) (nf : f.code.noFrames = true)
    (ct : ConstantTime isa (modeAArch64 (AesXts.xtsMode true)).pre (modeAArch64 (AesXts.xtsMode true)).pub f.code) :
    ConstantTime isa (unitAArch64 true).pre (unitAArch64 true).pub (Impl.AesXts.AArch64Unit.encrypt f) :=
  fun _ _ _ _ _ _ h₁ h₂ hq e₁ e₂ =>
    (encrypt_rel (UPre.of h₁) (UPre.of h₂) hq ok nf ct _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂).1

theorem decrypt_ct {e d : Impl.Aes.AArch64.Blocks} (okE : XtsOk true e.code) (nfE : e.code.noFrames = true)
    (ctE : ConstantTime isa (modeAArch64 (AesXts.xtsMode true)).pre (modeAArch64 (AesXts.xtsMode true)).pub e.code)
    (okD : XtsOk false d.code) (nfD : d.code.noFrames = true)
    (ctD : ConstantTime isa (modeAArch64 (AesXts.xtsMode false)).pre (modeAArch64 (AesXts.xtsMode false)).pub
      d.code) :
    ConstantTime isa (unitAArch64 false).pre (unitAArch64 false).pub (Impl.AesXts.AArch64Unit.decrypt e d) :=
  fun _ _ _ _ _ _ h₁ h₂ hq e₁ e₂ =>
    (decrypt_rel (UPre.of h₁) (UPre.of h₂) hq okE nfE ctE okD nfD ctD _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂).1

end VG.Proof.AesXts.AArch64.Unit

end

/-!
# XTS-AES on AArch64, without secret residue

The postconditions of `vg_aes_xts_encrypt_unit` and
`vg_aes_xts_decrypt_unit` read the memory on return only within the data
(`Scrub.ScrubAllOk`): each implementation, generic over the XTS
implementation it calls and without frames, returns with every register it
may leave secret cleared (`Impl.Scrub.AArch64.scrubAll`, in the function as emitted).
-/

@[expose] public section

namespace VG.Proof.AesXts.AArch64.Scrub

open VG.AArch64 VG.AArch64.Scrub
open VG.Proof.AesEcb (agree_of bytesAt_congr)

theorem encryptOk : ScrubAllOk (Spec.Xts.aesEncryptUnitContract abi 0) 0
    (Spec.Xts.aesUnitSig.retBits abi.ptrBits) :=
  scrubAllOk_regs0 (sig := Spec.Xts.aesUnitSig) (by decide) fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [_, _, _, _, _, n, _], _ =>
      simp only [Spec.Xts.aesUnitSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      intro key hk
      have h' := h key hk
      dsimp only [ArgWord.ofRaw] at h' ⊢
      have hd := agree_of hb.2.2.2.1
      rw [bytesAt_congr fun i hi => hd i (by have := AesEcb.n_le (pb := abi.ptrBits) n; omega_using [hi, this])]
      exact h'

theorem decryptOk : ScrubAllOk (Spec.Xts.aesDecryptUnitContract abi 0) 0
    (Spec.Xts.aesUnitSig.retBits abi.ptrBits) :=
  scrubAllOk_regs0 (sig := Spec.Xts.aesUnitSig) (by decide) fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [_, _, _, _, _, n, _], _ =>
      simp only [Spec.Xts.aesUnitSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      intro key hk
      have h' := h key hk
      dsimp only [ArgWord.ofRaw] at h' ⊢
      have hd := agree_of hb.2.2.2.1
      rw [bytesAt_congr fun i hi => hd i (by have := AesEcb.n_le (pb := abi.ptrBits) n; omega_using [hi, this])]
      exact h'

end VG.Proof.AesXts.AArch64.Scrub

end

/-!
# XTS-AES of data units on AArch64: `Verified`

Correctness (`encrypt_wp`, `decrypt_wp`) and constant time (`encrypt_ct`,
`decrypt_ct`) for any implementation `v` of the whole-block functions
(`XtsImpl`), a state satisfying the precondition (`unitSat`), and the shared
contracts of `Spec/Xts/Contract.lean`, with no stack: the calls keep the
return address in `x30`, which the functions save in the scratch buffer.
-/

@[expose] public section

namespace VG.Proof.AesXts.AArch64.Unit

open VG VG.AArch64 VG.Impl.AesXts.AArch64Unit
open VG.Proof.AesXts.AArch64 (XtsImpl)

theorem encrypt_keepsV (v : XtsImpl) : (encrypt v.enc).allInstrs keepsV = true := by
  simp only [encrypt, tweak, encSteal, swap, Code.allInstrs, v.encKeepsV]; decide +kernel

theorem decrypt_keepsV (v : XtsImpl) : (decrypt v.enc v.dec).allInstrs keepsV = true := by
  simp only [decrypt, tweak, decSteal, swap, Code.allInstrs, v.encKeepsV, v.decKeepsV]; decide +kernel

theorem encrypt_correct (v : XtsImpl) (s : State) (hs : (unitAArch64 true).pre s) :
    ∃ t s', Exec isa (encrypt v.enc) s t s' ∧ abiPreserved s s' ∧ (unitAArch64 true).post s s' :=
  WP.withPreservedV (encrypt_wp (UPre.of hs) v.encOk v.encNoFrames) (encrypt_keepsV v)

theorem decrypt_correct (v : XtsImpl) (s : State) (hs : (unitAArch64 false).pre s) :
    ∃ t s', Exec isa (decrypt v.enc v.dec) s t s' ∧ abiPreserved s s' ∧ (unitAArch64 false).post s s' :=
  WP.withPreservedV (decrypt_wp (UPre.of hs) v.encOk v.encNoFrames v.decOk v.decNoFrames) (decrypt_keepsV v)

/-- A state satisfying the precondition: AES-128, a data unit of one block
at `0x4000`, and the scratch buffer at `0x5000`. -/
def unitSat : State where
  gpr r := match r with
    | .x0 => 0x1000 | .x1 => 0x2000 | .x2 => 10 | .x3 => 0x3000 | .x4 => 0x4000 | .x5 => 16 | .x6 => 0x5000
    | _ => 0
  sp := 0x8000
  mem _ := 0
  rd := [⟨0x1000, 240⟩, ⟨0x2000, 240⟩, ⟨0x3000, 16⟩]
  wr := [⟨0x4000, 16⟩, ⟨0x5000, 2432⟩]

theorem encrypt_verified (v : XtsImpl) :
    Verified AArch64.target (encrypt v.enc) (Spec.Xts.aesEncryptUnitContract AArch64.abi) :=
  Verified.of_correct (encrypt_correct v) (encrypt_ct v.encOk v.encNoFrames v.encCt) (by
    sig_implies [Spec.Xts.aesEncryptUnitContract, Spec.Xts.aesUnitSig, Spec.Xts.aesUnitPre,
      Spec.Xts.aesEncryptUnitPost, unitAArch64, unitPre, unitPub, xtsOf, W, K, R, I, D, Len, S, schR, tschR, iR,
      dataR, scrR, AArch64.abi, AArch64.argRegs] [unitSat] using unitSat)

theorem decrypt_verified (v : XtsImpl) :
    Verified AArch64.target (decrypt v.enc v.dec) (Spec.Xts.aesDecryptUnitContract AArch64.abi) :=
  Verified.of_correct (decrypt_correct v)
    (decrypt_ct v.encOk v.encNoFrames v.encCt v.decOk v.decNoFrames v.decCt) (by
    sig_implies [Spec.Xts.aesDecryptUnitContract, Spec.Xts.aesUnitSig, Spec.Xts.aesUnitPre,
      Spec.Xts.aesDecryptUnitPost, unitAArch64, unitPre, unitPub, xtsOf, W, K, R, I, D, Len, S, schR, tschR, iR,
      dataR, scrR, AArch64.abi, AArch64.argRegs] [unitSat] using unitSat)

/-! ## The functions, as emitted

`vg_aes_xts_encrypt_unit` and `vg_aes_xts_decrypt_unit` with their cleanup
(`Impl.AesXts.AArch64Unit.Fn`), around an implementation `v` of
`vg_aes_xts_encrypt` and `vg_aes_xts_decrypt`: each meets its contract in
constant time and returns without secret residue (`VerifiedScrubbed`), which
is what its registration binds. What the cleanup needs of the code
(`Scrub.scrubSide`) is proved of each function's own instructions here,
once, with code that does nothing in the place of the functions it calls,
and of each implementation where it is defined (`XtsImpl.encScrub`,
`XtsImpl.decScrub`). -/

open VG.AArch64.Scrub

private theorem encrypt_all {p : Instr → Bool} (f : Impl.Aes.AArch64.Blocks)
    (h0 : sideAll p (encrypt ⟨"", .block [], ⟨[], [], []⟩, 0⟩) = true) (hc : sideAll p f.code = true) :
    sideAll p (encrypt f) = true := by
  simp only [encrypt, tweak, encSteal, sideAll, Bool.and_eq_true] at h0 ⊢
  simp only [h0, hc, and_self]

private theorem decrypt_all {p : Instr → Bool} (e d : Impl.Aes.AArch64.Blocks)
    (h0 : sideAll p (decrypt ⟨"", .block [], ⟨[], [], []⟩, 0⟩ ⟨"", .block [], ⟨[], [], []⟩, 0⟩) = true) (he : sideAll p e.code = true)
    (hd : sideAll p d.code = true) : sideAll p (decrypt e d) = true := by
  simp only [decrypt, tweak, decSteal, sideAll, Bool.and_eq_true] at h0 ⊢
  simp only [h0, he, hd, and_self]

private theorem encrypt_own :
    calleeSide (encrypt ⟨"", .block [], ⟨[], [], []⟩, 0⟩) Impl.AesXts.AArch64Unit.Fn.encryptOwn = true := by
  kernel_rfl

private theorem decrypt_own :
    calleeSide (decrypt ⟨"", .block [], ⟨[], [], []⟩, 0⟩ ⟨"", .block [], ⟨[], [], []⟩, 0⟩) Impl.AesXts.AArch64Unit.Fn.decryptOwn = true := by
  kernel_rfl

theorem encrypt_side (v : XtsImpl) :
    scrubSide (encrypt v.enc) 0 0 (Impl.AesXts.AArch64Unit.Fn.encryptOwn.union v.enc.clear) [] = true := by
  refine scrubSide_union0 ?_ (by decide)
    (encrypt_all v.enc (sideAll_union_left encrypt_own) (sideAll_union_right v.encScrub)) (by decide)
  simp only [encrypt, tweak, encSteal, swap, Code.aarch64Depth, Proof.Aes.AArch64.depth_of_noFrames v.encNoFrames]
  decide

theorem decrypt_side (v : XtsImpl) :
    scrubSide (decrypt v.enc v.dec) 0 0
      ((Impl.AesXts.AArch64Unit.Fn.decryptOwn.union v.enc.clear).union v.dec.clear) [] = true := by
  refine scrubSide_union0 ?_ (by decide)
    (decrypt_all v.enc v.dec (sideAll_union_left (sideAll_union_left decrypt_own))
      (sideAll_union_left (sideAll_union_right v.encScrub)) (sideAll_union_right v.decScrub))
    (linkRegs_union (by decide))
  simp only [decrypt, tweak, decSteal, swap, Code.aarch64Depth, Proof.Aes.AArch64.depth_of_noFrames v.encNoFrames,
    Proof.Aes.AArch64.depth_of_noFrames v.decNoFrames]
  decide

/-- `encrypt_scrubbed`, before the function is put in its frame. -/
theorem encrypt_scrubbed.body (v : XtsImpl) :
    VerifiedScrubbed AArch64.target (Impl.AesXts.AArch64Unit.Fn.encrypt.body v.enc)
      (Spec.Xts.aesEncryptUnitContract AArch64.abi) 0 :=
  verifiedScrubbedAll (api := Spec.Xts.aesEncryptUnitApi)
    { code := encrypt v.enc, verified := encrypt_verified v } _
    Proof.AesXts.AArch64.Scrub.encryptOk (encrypt_side v)

/-- `vg_aes_xts_encrypt_unit` as emitted, cleanup included. -/
theorem encrypt_scrubbed (v : XtsImpl) :
    VerifiedScrubbed AArch64.target (Impl.AesXts.AArch64Unit.Fn.encrypt v.enc)
      (Spec.Xts.aesEncryptUnitContract AArch64.abi (0 + 16 * 2 + 16)) 0 :=
  AArch64.framed_recorded (d := 2) .abi .abi (Proof.Modes.xtsEncrypt_local _) (encrypt_scrubbed.body v)
    (AArch64.recordable_scrubAll (encrypt_side v) (fun _ => AArch64.tablesCall_of_noIcall (AArch64.Scrub.noIcall_of_sideAll (encrypt_all v.enc (AArch64.Scrub.sideAll_union_left encrypt_own) (AArch64.Scrub.sideAll_union_right v.encScrub))))) (by decide)
    (AArch64.sat_regsOf [0, 0, 10, 0, 0, 16] (by decide) (by decide) (by decide +kernel) ⟨.inl rfl, by decide +kernel, by decide +kernel⟩)

/-- `decrypt_scrubbed`, before the function is put in its frame. -/
theorem decrypt_scrubbed.body (v : XtsImpl) :
    VerifiedScrubbed AArch64.target (Impl.AesXts.AArch64Unit.Fn.decrypt.body v.enc v.dec)
      (Spec.Xts.aesDecryptUnitContract AArch64.abi) 0 :=
  verifiedScrubbedAll (api := Spec.Xts.aesDecryptUnitApi)
    { code := decrypt v.enc v.dec, verified := decrypt_verified v } _
    Proof.AesXts.AArch64.Scrub.decryptOk (decrypt_side v)

/-- `vg_aes_xts_decrypt_unit` as emitted, cleanup included. -/
theorem decrypt_scrubbed (v : XtsImpl) :
    VerifiedScrubbed AArch64.target (Impl.AesXts.AArch64Unit.Fn.decrypt v.enc v.dec)
      (Spec.Xts.aesDecryptUnitContract AArch64.abi (0 + 16 * 2 + 16)) 0 :=
  AArch64.framed_recorded (d := 2) .abi .abi (Proof.Modes.xtsDecrypt_local _) (decrypt_scrubbed.body v)
    (AArch64.recordable_scrubAll (decrypt_side v) (fun _ => AArch64.tablesCall_of_noIcall (AArch64.Scrub.noIcall_of_sideAll (decrypt_all v.enc v.dec (AArch64.Scrub.sideAll_union_left (AArch64.Scrub.sideAll_union_left decrypt_own)) (AArch64.Scrub.sideAll_union_left (AArch64.Scrub.sideAll_union_right v.encScrub)) (AArch64.Scrub.sideAll_union_right v.decScrub))))) (by decide)
    (AArch64.sat_regsOf [0, 0, 10, 0, 0, 16] (by decide) (by decide) (by decide +kernel) ⟨.inl rfl, by decide +kernel, by decide +kernel⟩)

end VG.Proof.AesXts.AArch64.Unit
