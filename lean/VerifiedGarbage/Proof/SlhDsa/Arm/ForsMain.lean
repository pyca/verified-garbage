module

-- separate module: the correctness of the whole function, which builds in parallel with the taint analysis (`ForsTaint`) that `ForsCT` also needs.

public import VerifiedGarbage.Proof.Framework.Arm.CodeFp
meta import VerifiedGarbage.Proof.Framework.Arm.CodeFp
public import VerifiedGarbage.Proof.SlhDsa.Arm.ForsTree
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on ARMv7: `forsSign`, the whole function

The prologue (`front_ok`, `ForsBase.lean`), the trees (`trees_ok`,
`ForsTree.lean`), `T_k` of the roots (`pk_ok`: lane 0 of `B`'s address
`FORS_ROOTS`, `kp`, 0, 0, `thash4` on that lane alone, its output to `oMsg`),
the restores (`fin_ok`), and so `forsContract`'s postcondition with the
calling convention kept (`fors_wp`, `fors_correct`): the signature is
`fors_sign`'s (`sig_eq`), and `fors_pkFromSig` of it is `T_k` of the roots
(`Lemmas.forsPkFromSig_forsSign`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Fors

open VG VG.Arm VG.Arm.Steps
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout thashCall)
open VG.Proof.SlhDsa.Arm.Blocks
open VG.Proof.SlhDsa.Arm.VerifyBase
open VG.Proof.SlhDsa.Arm.VerifyFors (rB)
open VG.Proof.SlhDsa.X86_64.Fors (node sib)

variable {p : Params} {σ : State} {S SG : BitVec 32} {KP : Nat} {pk a16 sk : List Byte}

/-! ## Writes through another base register -/

section
variable (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk)
include hP hE

/-- `setField b d v`, with `b = scratch + ob`. -/
theorem fieldX_ok {u : State} (hb : Base hE u) {b : Reg} (hb12 : b ≠ .r12) {ob d v : Nat}
    (hbv : u.gpr b = S + BitVec.ofNat 32 ob) (hd : d < 4096) (hod : ob + d + 4 ≤ 65536) (hv : v < 2 ^ 32)
    (hW : WOk p S SG ⟨at' S (ob + d), 4⟩) {is : List Instr} {Q : State → Prop}
    (k : ∀ u', Base hE u' → (∀ g, g ≠ .r12 → u'.gpr g = u.gpr g) → bytesAt u'.mem (at' S (ob + d)) 4 = toByte v 4 →
      Frame [⟨at' S (ob + d), 4⟩] u.mem u'.mem → WP isa (.block is) u' Q) :
    WP isa (.block (Impl.SlhDsa.Arm.setField b d v ++ is)) u Q := by
  have hf := hE.scr_fit
  have ea : at' (u.gpr b) d = at' S (ob + d) := by rw [hbv, hE.scr_at (by omega_using [hod])]
  refine setField_ok hb12 hd hv (by rw [hbv, hE.scr_toNat (by omega_using [hod])]; omega_using [hod, hf])
    (by rw [ea]; exact in_scr (hE.scr_mem hb.wr) hod) fun u' f => ?_
  rw [ea] at f
  exact k u' (hb.mono hP f.keep.rd f.keep.wr f.keep.sp (f.gpr _ (by decide)) (f.gpr _ (by decide)) f.frame
    fun r hr => by rw [List.mem_singleton.mp hr]; exact hW) f.gpr f.bytes f.frame

/-- `setFieldR b d r`, with `b = scratch + ob`. -/
theorem fieldRX_ok {u : State} (hb : Base hE u) {b r : Reg} (hb12 : b ≠ .r12) {ob d : Nat}
    (hbv : u.gpr b = S + BitVec.ofNat 32 ob) (hd : d < 4096) (hod : ob + d + 4 ≤ 65536)
    (hW : WOk p S SG ⟨at' S (ob + d), 4⟩) {is : List Instr} {Q : State → Prop}
    (k : ∀ u', Base hE u' → (∀ g, g ≠ .r12 → u'.gpr g = u.gpr g) →
      bytesAt u'.mem (at' S (ob + d)) 4 = toByte (u.gpr r).toNat 4 →
      Frame [⟨at' S (ob + d), 4⟩] u.mem u'.mem → WP isa (.block is) u' Q) :
    WP isa (.block (Impl.SlhDsa.Arm.setFieldR b d r ++ is)) u Q := by
  have hf := hE.scr_fit
  have ea : at' (u.gpr b) d = at' S (ob + d) := by rw [hbv, hE.scr_at (by omega_using [hod])]
  refine setFieldR_ok hb12 hd (by rw [hbv, hE.scr_toNat (by omega_using [hod])]; omega_using [hod, hf])
    (by rw [ea]; exact in_scr (hE.scr_mem hb.wr) hod) fun u' f => ?_
  rw [ea] at f
  exact k u' (hb.mono hP f.keep.rd f.keep.wr f.keep.sp (f.gpr _ (by decide)) (f.gpr _ (by decide)) f.frame
    fun r hr => by rw [List.mem_singleton.mp hr]; exact hW) f.gpr f.bytes f.frame

end

/-! ## `T_k` of the roots -/

/-- What `thash4` changes on the lanes `B` is allowed. -/
theorem wok_tchB (hP : FP p) (S SG : BitVec 32) : ∀ r ∈ tch p.n S Layout.oB Layout.strideB, WOk p S SG r := by
  have hn := hP.n32
  intro r hr
  rcases tch_mem hr with ⟨k, hk, rfl⟩ | rfl
  · exact wok_scr (VerifyFors.laneB_tail_mem S hk) (sub_scr S (by flay) (by flay)) (.inr (by flay)) (.inr (by flay))
      (by flay)
  · exact wok_work S SG (by omega_using [])

/-- The fields of lane 0 of `B`: `FORS_ROOTS`, `kp`, 0, 0. -/
theorem pkFields_ok (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) {u : State} (hb : Base hE u) :
    WP isa (.block (Impl.SlhDsa.Arm.lea .r1 .r4 (Layout.laneB 0) ++
      Impl.SlhDsa.Arm.setField .r1 ((Wots4.L p).adrsOff + 16) 4 ++ Impl.SlhDsa.Arm.setFieldR .r1 ((Wots4.L p).adrsOff + 20) .r5 ++
      Impl.SlhDsa.Arm.setField .r1 ((Wots4.L p).adrsOff + 24) 0 ++ Impl.SlhDsa.Arm.setField .r1 ((Wots4.L p).adrsOff + 28) 0)) u
      (fun u' => Base hE u' ∧ (∀ g, g ≠ .r1 → g ≠ .r12 → u'.gpr g = u.gpr g) ∧
        bytesAt u'.mem (at' S (Layout.laneB 0 + p.n + 16)) 4 = toByte 4 4 ∧
        bytesAt u'.mem (at' S (Layout.laneB 0 + p.n + 20)) 4 = toByte KP 4 ∧
        bytesAt u'.mem (at' S (Layout.laneB 0 + p.n + 24)) 4 = toByte 0 4 ∧
        bytesAt u'.mem (at' S (Layout.laneB 0 + p.n + 28)) 4 = toByte 0 4 ∧
        Frame [⟨at' S (Layout.laneB 0 + p.n + 16), 16⟩] u.mem u'.mem) := by
  have hn := hP.n32
  rw [← List.append_nil (Impl.SlhDsa.Arm.setField .r1 ((Wots4.L p).adrsOff + 28) 0)]
  simp only [List.append_assoc, Layout.adrsOff]
  refine lea_ok (.inl (by decide)) fun u₀ v₀ => ?_
  have hb₀ := hb.upd v₀ (by decide) (by decide)
  have e1 : u₀.gpr .r1 = S + BitVec.ofNat 32 (Layout.laneB 0) := by rw [v₀.gpr, hb.r4]
  have W : ∀ d, 16 ≤ d → d ≤ 28 → WOk p S SG ⟨at' S (Layout.laneB 0 + (p.n + d)), 4⟩ := fun d h₁ h₂ =>
    wok_laneB0 hP S SG (by omega_using [h₁]) (by omega_using [h₂, hn])
  refine fieldX_ok hP hE hb₀ (by decide) e1 (by flay) (by flay) (by decide) (W 16 (by decide) (by decide))
    fun u₁ hb₁ g₁ y₁ f₁ => ?_
  refine fieldRX_ok hP hE hb₁ (r := .r5) (by decide) (by rw [g₁ _ (by decide), e1]) (by flay) (by flay)
    (W 20 (by decide) (by decide)) fun u₂ hb₂ g₂ y₂ f₂ => ?_
  refine fieldX_ok hP hE hb₂ (by decide) (by rw [g₂ _ (by decide), g₁ _ (by decide), e1]) (by flay) (by flay)
    (by decide) (W 24 (by decide) (by decide)) fun u₃ hb₃ g₃ y₃ f₃ => ?_
  refine fieldX_ok hP hE hb₃ (by decide) (by rw [g₃ _ (by decide), g₂ _ (by decide), g₁ _ (by decide), e1])
    (by flay) (by flay) (by decide) (W 28 (by decide) (by decide)) fun u₄ hb₄ g₄ y₄ f₄ => WP.block_nil ?_
  rw [g₁ _ (by decide), hb₀.r5, Wots4.toNat_small hE.kp] at y₂
  have K : ∀ {m m' : Mem} {d e : Nat}, Frame [⟨at' S (Layout.laneB 0 + (p.n + d)), 4⟩] m m' → d + 4 ≤ e ∨ e + 4 ≤ d →
      d ≤ 28 → e ≤ 28 → bytesAt m' (at' S (Layout.laneB 0 + (p.n + e))) 4 = bytesAt m (at' S (Layout.laneB 0 + (p.n + e))) 4 :=
    fun hf h h₁ h₂ => keepB hf (by omega_using [h]) (by flay) (by flay)
  refine ⟨hb₄, fun g h1 h12 => by rw [g₄ g h12, g₃ g h12, g₂ g h12, g₁ g h12, v₀.other _ h1], ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.add_assoc, K f₄ (by omega_using []) (by omega_using []) (by omega_using []),
      K f₃ (by omega_using []) (by omega_using []) (by omega_using []),
      K f₂ (by omega_using []) (by omega_using []) (by omega_using []), y₁]
  · rw [Nat.add_assoc, K f₄ (by omega_using []) (by omega_using []) (by omega_using []),
      K f₃ (by omega_using []) (by omega_using []) (by omega_using []), y₂]
  · rw [Nat.add_assoc, K f₄ (by omega_using []) (by omega_using []) (by omega_using []), y₃]
  · rw [Nat.add_assoc, y₄]
  · have s : ∀ {d : Nat}, 16 ≤ d → d ≤ 28 → ∀ r ∈ [(⟨at' S (Layout.laneB 0 + (p.n + d)), 4⟩ : Region)],
        ∃ R ∈ [(⟨at' S (Layout.laneB 0 + p.n + 16), 16⟩ : Region)], Region.Sub r R := fun h₁ h₂ r hr => by
      rw [List.mem_singleton.mp hr]
      exact ⟨_, List.mem_singleton_self _, sub_scr S (by omega_using [h₁]) (by omega_using [h₂])⟩
    rw [← v₀.mem]
    exact (((f₁.sub (s (by decide) (by decide))).trans (f₂.sub (s (by decide) (by decide)))).trans
      (f₃.sub (s (by decide) (by decide)))).trans (f₄.sub (s (by decide) (by decide)))


/-- `T_k` of the roots in lane 0 of `B`, to `oMsg`. -/
theorem pk_ok (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) (T : Thash4Impl p.family p.n) (name : String)
    {u : State} (hb : Base hE u)
    (hroots : ∀ i < p.k, bytesAt u.mem (at' S (rB p i)) p.n = node p sk pk a16 KP i p.a) :
    WP isa (Impl.SlhDsa.Arm.Fors.pkFors ⟨p.n, p.len⟩ p.k name T.code) u (fun u' => Base hE u' ∧
      bytesAt u'.mem (at' S Layout.oMsg) p.n =
        Spec.SlhDsa.T p pk (fld a16 FORS_ROOTS KP 0 0) ((List.range p.k).flatMap fun i => node p sk pk a16 KP i p.a) ∧
      ∀ {o l : Nat}, o + l ≤ p.forsSigLen → bytesAt u'.mem (at' SG o) l = bytesAt u.mem (at' SG o) l) := by
  have hn := hP.n32
  have h4 := hP.n4
  have hf := hE.scr_fit
  have hkb := hP.kb
  have hk := hP.k33
  have hkn : p.k * p.n ≤ 33 * 32 := Nat.mul_le_mul hk hn
  have h8 : (p.n + 32 + p.k * p.n) % 8 = 0 := by
    have h1 := hP.sz.n8
    have h2 : p.k * p.n % 8 = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h1) (Nat.dvd_mul_left _ _))
    omega_using [h1, h2]
  have h16 := Wots4.Env.a16_len hE.env
  have hpk := Wots4.Env.pk_len hE.env
  have eB : Layout.oB = Layout.laneB 0 := rfl
  unfold Impl.SlhDsa.Arm.Fors.pkFors
  refine WP.seq (WP.mono (pkFields_ok hP hE hb) fun u₁ ⟨hb₁, g₁, y16, y20, y24, y28, f₁⟩ => ?_)
  refine WP.seq (tcall_wp (o := Layout.oB) (st := Layout.strideB) (len := p.n + 32 + p.k * p.n) (by flay) (by flay)
    (by omega_using []) h8 (by simp only [Layout.strideB]; omega_using [hkb]) (by simp only [Layout.strideB]; omega_using [hn])
    hP.vp.fam.lenK hf T name hb₁.r4 (hE.scr_mem hb₁.wr)
    (hb₁.env.midAt (hb₁.env.seedB 0 (by decide))) fun u₂ r₂ w₂ sp₂ pr₂ f₂ out₂ => ?_)
  have hb₂ := hb₁.mono hP r₂ w₂ sp₂ (pr₂ _ (by decide) (by decide)) (pr₂ _ (by decide) (by decide)) f₂ (wok_tchB hP S SG)
  refine lea_ok (.inl (by decide)) fun u₃ v₃ => ?_
  have hb₃ := hb₂.upd v₃ (by decide) (by decide)
  have e0 : u₃.gpr .r0 = S + BitVec.ofNat 32 (Layout.laneB 0 + (Wots4.L p).msgOff) := by rw [v₃.gpr, hb₂.r4]
  have a0 : at' (u₃.gpr .r0) 0 = at' S (Layout.oB + p.n + 32) := by
    rw [e0, hE.scr_at (by flay), Nat.add_zero, eB]; rfl
  refine WP.mono (copyWords_ok (s := u₃) (t := .r4) (sr := .r0) (d₁ := 0) (d₂ := Layout.oMsg) (w := p.n / 4) (by decide)
    (by decide) (by omega_using [h4, hn]) (by flay) (by rw [e0, hE.scr_toNat (by flay)]; flay)
    (by rw [hb₃.r4]; flay) (by rw [a0, h4]; exact in_scr' (hE.scr_mem hb₃.wr) (by flay))
    (by rw [hb₃.r4, h4]; exact in_scr (hE.scr_mem hb₃.wr) (by flay))
    (by rw [hb₃.r4, a0, h4]; exact disj_scr S (.inl (by flay)) (by flay) (by flay))) fun u₄ c => ?_
  rw [hb₃.r4, a0, h4] at c
  have hb₄ := hb₃.mono hP c.keep.rd c.keep.wr c.keep.sp (c.gpr _ (by decide) (by decide))
    (c.gpr _ (by decide) (by decide)) c.frame fun r hr => by
      rw [List.mem_singleton.mp hr]; exact wok_msg S SG (by flay) (by flay)
  refine ⟨hb₄, ?_, fun {o l} h => ?_⟩
  · rw [bytesAt_ext fun q hq => c.bytes q hq, v₃.mem, out₂]
    -- the lane's message
    have kp1 : ∀ {o' l' : Nat}, o' + l' ≤ Layout.laneB 0 + p.n + 16 ∨ Layout.laneB 0 + p.n + 32 ≤ o' →
        o' + l' ≤ 65536 → bytesAt u₁.mem (at' S o') l' = bytesAt u.mem (at' S o') l' := fun h₁ h₂ =>
      keepB f₁ h₁ h₂ (by flay)
    have hkey : bytesAt u₁.mem (at' S Layout.oB) p.n = pk := by
      rw [eB, kp1 (.inl (by omega_using [])) (by flay)]; exact hb.env.seedB 0 (by decide)
    have hk0 : bytesAt u₁.mem (at' S (Layout.laneB 0)) p.n = pk := by rw [← eB]; exact hkey
    have ha0 : bytesAt u₁.mem (at' S (Layout.laneB 0 + p.n)) 16 = a16 := by
      rw [kp1 (.inl (by omega_using [])) (by flay)]; exact hb.env.adrsB 0 (by decide)
    have hr0 : bytesAt u₁.mem (at' S (Layout.laneB 0 + p.n + 32)) (p.k * p.n) =
        (List.range p.k).flatMap fun i => node p sk pk a16 KP i p.a := by
      rw [bytesAt_flat]
      refine Proof.SlhDsa.flatMap_range_congr fun i hi => ?_
      have hri := rB_le hP hi
      simp only [rB, Layout.laneB, Layout.oB, Layout.strideB] at hri
      rw [← at'_add, kp1 (.inr (by omega_using [])) (by flay)]
      exact hroots i hi
    have hmsg : bytesAt u₁.mem (at' S Layout.oB) (p.n + 32 + p.k * p.n) = pk ++ adrsOf a16 4 KP 0 0 ++
        (List.range p.k).flatMap fun i => node p sk pk a16 KP i p.a := by
      rw [eB, lane_msg hk0 ha0 y16 y20 y24 y28, hr0]
    rw [hkey, hmsg, hP.vp.fam.tw.T _ _ _ hpk (adrsOf_length h16 _ _ _ _)]
    simp only [adrsOf, fld, List.append_assoc, FORS_ROOTS]
  · have hd : ∀ {R : Region} {o' l' : Nat}, R = ⟨at' S o', l'⟩ → o' + l' ≤ Layout.oSigTmp →
        Region.Disjoint ⟨at' SG o, l⟩ R := fun e h' => by rw [e]; exact hE.dsig h h'
    have hl : l ≤ 2 ^ 64 := by have := hP.sigLen; omega_using [h, this]
    rw [bytesAt_frame c.frame (fun r hr => hd (List.mem_singleton.mp hr) (by flay)) hl, v₃.mem,
      bytesAt_frame f₂ (fun r hr => ?_) hl,
      bytesAt_frame f₁ (fun r hr => hd (List.mem_singleton.mp hr) (by flay)) hl]
    rcases tch_mem hr with ⟨k, hk, rfl⟩ | rfl
    · exact hd rfl (by flay)
    · exact hd rfl (by flay)


/-! ## The restores -/

theorem restore_ok (hE : Entry p σ S SG KP pk a16 sk) {t : State} (hb : Base hE t) {Q : State → Prop}
    (k : ∀ t', t'.mem = t.mem → t'.sp = t.sp → (∀ r ∈ preserved, r ≠ .r11 → t'.gpr r = σ.gpr r) → Q t') :
    WP isa (.block (Impl.SlhDsa.Arm.restoreRegs 2 Impl.SlhDsa.Arm.Fors.saved)) t Q := by
  have hf := hE.scr_fit
  refine WP.mono (restoreRegsAt_ok (s := t) (o := Layout.oSave 2 0) (rs := saved) (by decide) (by decide)
    (by rw [hb.r4]; simp only [oSave2_eq, saved, Impl.SlhDsa.Arm.Fors.saved, List.length_cons, List.length_nil]
        omega_using [hf])
    (by rw [hb.r4]; exact in_scr' (hE.scr_mem hb.wr) (by decide))) fun t' rp => k t' rp.mem rp.keep.sp fun r hr h11 => ?_
  rw [hb.r4] at rp
  have H : ∀ i (h : i < saved.length), t'.gpr (saved[i]'h) = σ.gpr (saved.getD i .r4) := fun i h => by
    rw [rp.regs i h, ← at'_add, oSave2_eq, Nat.mul_zero, Nat.add_zero]
    exact hb.saved i h
  simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H 0 (by decide)
  · exact H 1 (by decide)
  · exact H 2 (by decide)
  · exact H 3 (by decide)
  · exact H 4 (by decide)
  · exact H 5 (by decide)
  · exact H 6 (by decide)
  · exact absurd rfl h11
  · exact H 7 (by decide)

/-! ## The signature -/

/-- The signature the trees leave: each tree's private key value, then its
authentication path. -/
theorem sig_eq {m : Mem} {md : List Byte} {kp : Nat} {ix : Nat → Nat}
    (hix : ∀ i < p.k, ix i = (base2b md p.a p.k).getD i 0)
    (skp : ∀ t < p.k, bytesAt m (at' SG (t * tsl p)) p.n = forsSkGen p sk pk (forsAdrs a16 kp) (t * 2 ^ p.a + ix t))
    (auth : ∀ t < p.k, ∀ r < p.a, bytesAt m (at' SG (t * tsl p + p.n + r * p.n)) p.n =
      forsNode p sk (t * 2 ^ (p.a - r) + (ix t / 2 ^ r ^^^ 1)) r pk (forsAdrs a16 kp)) :
    bytesAt m (State.addr SG) p.forsSigLen = forsSign p md sk pk (forsAdrs a16 kp) := by
  rw [sigLen_eq, bytesAt_flat, forsSign_eq]
  refine Proof.SlhDsa.flatMap_range_congr fun i hi => ?_
  have e : tsl p = p.n + p.a * p.n := by simp only [tsl]; rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  rw [show bytesAt m (State.addr SG + BitVec.ofNat 64 (i * tsl p)) (tsl p) =
    bytesAt m (State.addr SG + BitVec.ofNat 64 (i * tsl p)) (p.n + p.a * p.n) by rw [← e], bytesAt_add, bytesAt_flat]
  simp only [forsSigPart]
  rw [← hix i hi]
  congr 1
  · exact skp i hi
  · refine Proof.SlhDsa.flatMap_range_congr fun r hr => ?_
    rw [ofNat_add', ofNat_add', ← Nat.add_assoc]
    exact auth i hi r hr


/-! ## The whole function -/

/-- What `forsSign` does, from the entry state `σ`. -/
structure FinPost (hE : Entry p σ S SG KP pk a16 sk) (s' : State) : Prop where
  cs : ∀ r ∈ preserved, r ≠ .r11 → s'.gpr r = σ.gpr r
  sp : s'.sp = σ.sp
  frame : Frame (fch p S SG) σ.mem s'.mem
  env : Env p s'.mem S pk a16
  sig : bytesAt s'.mem (State.addr SG) p.forsSigLen =
    forsSign p (mdAt p σ.mem S) sk pk (forsAdrs a16 KP)
  msg : bytesAt s'.mem (at' S Layout.oMsg) p.n =
    Spec.SlhDsa.T p pk (fld a16 FORS_ROOTS KP 0 0) ((List.range p.k).flatMap fun i => node p sk pk a16 KP i p.a)

theorem fors_wp (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) (T : Thash4Impl p.family p.n) (t4name ln : String) :
    WP isa (Impl.SlhDsa.Arm.Fors.forsSign ⟨p.n, p.len⟩ p.a p.k t4name ln T.code) σ (FinPost hE) := by
  unfold Impl.SlhDsa.Arm.Fors.forsSign
  refine WP.seq (WP.mono (front_ok hP hE) fun u ⟨hb, r8, r7⟩ => ?_)
  have h0 : TL hE 0 u := ⟨hb, by rw [r7]; rfl, by rw [r8, Nat.zero_mul]; exact (BitVec.add_zero SG).symm,
    fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ h => absurd h (Nat.not_lt_zero _)⟩
  refine WP.seq (WP.mono (trees_ok hP hE T t4name ln h0) fun u₁ hl => ?_)
  refine WP.seq (WP.mono (pk_ok hP hE T t4name hl.base hl.roots) fun u₂ ⟨hb₂, m₂, s₂⟩ => ?_)
  refine restore_ok hE hb₂ fun s' hm hsp hcs => ⟨hcs, by rw [hsp, hb₂.sp], by rw [hm]; exact hb₂.frame,
    by rw [hm]; exact hb₂.env, ?_, by rw [hm, m₂]⟩
  have hs := s₂ (o := 0) (l := p.forsSigLen) (by omega_using [])
  rw [at0] at hs
  rw [hm, hs]
  refine sig_eq (ix := ixOf σ S p) (fun i _ => rfl) hl.skp fun t ht r hr => ?_
  exact hl.auth t ht r hr

/-- The entry facts of a state of the precondition. -/
theorem entry_of {s : State} (h : (forsContract p).pre s) :
    ∃ pk a16, Entry p s (s.gpr .r0) (s.gpr .r1) (s.gpr .r2).toNat pk a16
      (bytesAt s.mem (at' (s.gpr .r0) Layout.oSkSeed) p.n) := by
  obtain ⟨hreg, ⟨pk, a16, henv⟩⟩ := h
  exact ⟨pk, a16, rfl, rfl, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq], (s.gpr .r2).isLt, hreg, henv, rfl⟩

/-- `forsSign` writes `r11` only if `thash4` does. -/
theorem forsSign_fp (L : Layout) (a k : Nat) (t4name ln : String) {t4 : Prog isa} (h : noFp t4 = true) :
    noFp (Impl.SlhDsa.Arm.Fors.forsSign L a k t4name ln t4) = true := by
  have hl := Levels.levels_fp L t4name h
  code_fp

/-- The first part of `Verified`: from every state of the precondition,
`forsSign` returns, keeping what the calling convention keeps, in a state of
the postcondition. -/
theorem fors_correct (hP : FP p) (T : Thash4Impl p.family p.n) (t4name ln : String) :
    ∀ s, (forsContract p).pre s → ∃ t s', Exec isa (Impl.SlhDsa.Arm.Fors.forsSign ⟨p.n, p.len⟩ p.a p.k t4name ln T.code)
      s t s' ∧ abiPreserved s s' ∧ (forsContract p).post s s' := by
  intro s hpre
  obtain ⟨pk, a16, hE⟩ := entry_of hpre
  obtain ⟨t, s', he, q⟩ := fors_wp hP hE T t4name ln
  refine ⟨t, s', he, ⟨regs_fp q.cs (Exec.fp (forsSign_fp _ _ _ t4name ln T.fp) he), q.sp⟩, ?_⟩
  intro pk' a16' sk' henv' hsk'
  have henv := hE.env
  obtain ⟨rfl, rfl⟩ := env_unique henv henv'
  have e₃ : sk' = bytesAt s.mem (at' (s.gpr .r0) Layout.oSkSeed) p.n := hsk'.symm
  subst e₃
  have h16 := Wots4.Env.a16_len henv
  have hkp := (s.gpr .r2).isLt
  refine ⟨q.env, q.sig, ?_, q.frame⟩
  rw [q.msg, forsPkFromSig_forsSign hP.n32 (by have := hP.ka; omega_using [this]) _ _ _
    (X86_64.Fors.forsAdrs_length h16 _), X86_64.Fors.roots_adrs h16 _ hkp]

end VG.Proof.SlhDsa.Arm.Fors
