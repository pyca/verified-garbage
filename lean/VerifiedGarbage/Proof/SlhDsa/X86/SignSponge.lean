module

public import VerifiedGarbage.Proof.SlhDsa.X86.SignCall
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86.CallWith
import VerifiedGarbage.Proof.Sha3.X86.Stream.Absorb
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.X86.SampleSetup
import VerifiedGarbage.Proof.SlhDsa.X86.Copy
public import VerifiedGarbage.Proof.Framework.X86.SseTaint

-- separate module: the sponge's calls, built in parallel with the prologue

/-!
# SLH-DSA (SHAKE) on x86 (32-bit), `sign`: the sponge

Untrusted: everything here is checked by Lean. In the leaf's body (`Ctx`):
zeroing the Keccak state at `oStream` (`zero_piece`), and the calls of
`vg_keccak_absorb`, `vg_keccak_pad` and `vg_keccak_squeeze` on it
(`kabs_piece`, `kpad_piece`, `ksqz_piece`), from ML-KEM's lemmas on their
calls (`SignKeccak.lean`). Each changes memory only in the state, the
working space at `oSigTmp`, the 40 bytes of stack below `esp` and, for a
squeeze, its output.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.Sign

open VG VG.X86 VG.X86.Wp
open VG.Spec.SlhDsa (Params)
open VG.Spec.Sha3 (bytesAt stateAt rates absorb pad squeezeFrom Repr)
open VG.Proof.Sha3.X86 (reg32)
open VG.Proof.MlKem.X86 (Piece P0 E0 frameR KBufs Within absorb_stack pad_stack squeeze_stack absorb_nosp pad_nosp
  squeeze_nosp toNat_ofNat32)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Impl.SlhDsa.X86.Shake (Arg rs6 rs5 setArgs kabs kpad ksqz zeroState)

section
variable {p : Params} {stack : Nat} {A B : State → State → Prop}

/-! ## Zeroing the state -/

theorem zero_ok {s₀ t : State} (he : Ent p stack s₀) (hn : p.n ≤ 32) (hc : Ctx p stack s₀ t) :
    WP isa (.block zeroState) t fun t' => Ctx p stack s₀ t' ∧ Frame [⟨ST s₀, 200⟩] t.mem t'.mem ∧
      stateAt t'.mem (ST s₀) = Spec.Sha3.zero := by
  rw [zeroState, List.map_eq_flatMap]
  refine wp_movi fun t1 u1 => ?_
  obtain e1 : t1.gpr .ebx = arg s₀ 7 := by rw [u1.other _ (by decide), hc.ebx]
  let Inv : Nat → State → Prop := fun k s => s.gpr = t1.gpr ∧ s.rd = t1.rd ∧ s.wr = t1.wr ∧
    Frame [⟨ST s₀, 200⟩] t1.mem s.mem ∧ ∀ j < k, s.mem.readW (ST s₀ + BitVec.ofNat 64 (4 * j)) 32 = 0
  refine WP.mono (wp_range_flatMap (M := isa) Inv (fun k s hk h => ?_) 50 (Nat.le_refl _) t1
    ⟨rfl, rfl, rfl, Frame.refl _ _, fun j hj => absurd hj (Nat.not_lt_zero j)⟩) fun t' ⟨g, rd, wr, fr, z⟩ => ?_
  · have hb : s.gpr .ebx = arg s₀ 7 := by rw [h.1, e1]
    obtain ea : addr (arg s₀ 7) (Layout.oStream + 4 * k) = ST s₀ + BitVec.ofNat 64 (4 * k) := by
      rw [show addr (arg s₀ 7) (Layout.oStream + 4 * k) = at' (SA s₀) (Layout.oStream + 4 * k) from
        scr_ea he (by have : Layout.oStream = 30560 := rfl; have : scrLen = 65536 := rfl; omega_arith)]
      simp only [at', BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    obtain hin : InRegions s.wr (addr (arg s₀ 7) (Layout.oStream + 4 * k)) 4 := by
      rw [ea, h.2.2.1, u1.wr, hc.wr, he.pre.wr]
      refine ⟨SC s₀, by simp, ?_⟩
      simp only [ST, at', BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      exact Offset.contains_base _ (by have : Layout.oStream = 30560 := rfl; have : scrLen = 65536 := rfl; omega_arith)
        (by have : Layout.oStream = 30560 := rfl; omega_arith)
    refine wp_stm (o := Layout.oStream + 4 * k) hb hin fun s' m => WP.block_nil
      ⟨by rw [m.gpr, h.1], by rw [m.rd, h.2.1], by rw [m.wr, h.2.2.1], ?_, fun j hj => ?_⟩
    · rw [m.mem, ea]
      exact h.2.2.2.1.writeW (List.mem_singleton_self _) _ (by
        have := Offset.contains_base (ST s₀) (d := 4 * k) (n := 4) (k := 200) (by omega_using [hk]) (by omega_using [hk])
        exact this)
    · rw [m.mem, ea, h.1, u1.gpr]
      by_cases e : j = k
      · subst e; exact Mem.readW_writeW_self32 _ _ _
      · rw [Mem.readW_writeW_sep (Offset.sep _ (by omega_using [e, hj, hk]) (by omega_using [hk, hj]) (by omega_using [hk]))
          (by decide)]
        exact h.2.2.2.2 j (by omega_using [hj, e])
  · have hc1 : Ctx p stack s₀ t1 := hc.regs u1.rd u1.wr u1.mem (u1.other _ (by decide)) (u1.other _ (by decide))
    refine ⟨hc1.keep he hn rd wr (by rw [g]) (by rw [g]) fr fun r hr => ?_, by rw [← u1.mem]; exact fr,
      Proof.MlKem.X86.Sample.stateAt_zero fun j hj => ?_⟩
    · simp only [List.mem_singleton] at hr; subst hr; exact st_free hn
    · have e := Mem.readW_byte t'.mem (ST s₀ + BitVec.ofNat 64 (4 * (j / 4))) (i := j % 4) (by omega_using [])
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, show 4 * (j / 4) + j % 4 = j by omega_using [],
        z (j / 4) (by omega_using [hj])] at e
      rw [e]
      apply BitVec.eq_of_toNat_eq
      simp

theorem zero_piece (hn : p.n ≤ 32) (hA : ∀ s₀ s, Ent p stack s₀ → A s₀ s → Ctx p stack s₀ s)
    (hQ : ∀ s₀ s s', Ent p stack s₀ → A s₀ s → Ctx p stack s₀ s' → Frame [⟨ST s₀, 200⟩] s.mem s'.mem →
      stateAt s'.mem (ST s₀) = Spec.Sha3.zero → B s₀ s') :
    Piece (Ent p stack) (SPub p) A B (.block zeroState) :=
  pieceSse [.ebx] (fun s₀ s h₀ ha =>
      (zero_ok h₀ hn (hA s₀ s h₀ ha)).mono fun s' ⟨c, f, z⟩ => hQ s₀ s s' h₀ ha c f z)
    (fun s₀ s₀' s s' h₀ h₀' hq ha ha' r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      rw [(hA s₀ s h₀ ha).ebx, (hA s₀' s' h₀' ha').ebx, hq.args 7 (by decide)]) (hc := .block [] 1024) rfl

/-! ## Absorbing -/

/-- The arguments of a call of `vg_keccak_absorb`. -/
abbrev absArgs (src len pos : Arg) : List (Reg × Arg) :=
  [(.edx, pos), (.eax, .scr Layout.oStream), (.ecx, .imm 136), (.esi, src), (.edi, len),
    (.ebp, .scr Impl.SlhDsa.X86.Shake.oKs)]

/-- The position `vg_keccak_absorb` returns. -/
theorem absorb_eax {s s₂ : State} {E S D W : BitVec 32} {pos len : Nat} (hesp : s.gpr .esp = E)
    (ha : AbsArgs s S D W 136 pos len) (hE : 40 ≤ E.toNat) (hlen : len < 2 ^ 32) (hpos : pos < 2 ^ 32)
    {rd wr : List Region} (post : Proof.Sha3.absorbX86.post ((pushed rs6 s).callEntry.withRegions rd wr) s₂) :
    (s₂.gpr .eax).toNat = (pos + len) % 136 := by
  obtain fit : 4 * rs6.length + 4 ≤ (s.gpr .esp).toNat := by
    rw [hesp]; simp only [List.length_cons, List.length_nil]; omega_using [hE]
  obtain a1 : arg (pushed rs6 s).callEntry 1 = BitVec.ofNat 32 136 := by
    rw [callEntry_arg fit (by decide) (by decide)]; exact ha.rate
  obtain a2 : arg (pushed rs6 s).callEntry 2 = BitVec.ofNat 32 pos := by
    rw [callEntry_arg fit (by decide) (by decide)]; exact ha.pos
  obtain a4 : arg (pushed rs6 s).callEntry 4 = BitVec.ofNat 32 len := by
    rw [callEntry_arg fit (by decide) (by decide)]; exact ha.len
  have := post.2
  simp only [arg_withRegions, a1, a2, a4, toNat_ofNat32 hlen, toNat_ofNat32 hpos,
    toNat_ofNat32 (show 136 < 2 ^ 32 by decide)] at this
  exact this

/-- The regions a call of a sponge function changes are free. -/
theorem kfree {s₀ : State} (he : Ent p stack s₀) (hn : p.n ≤ 32) {a b : Nat} (ha : a ≤ 40) (hb : b ≤ 40) :
    ∀ r ∈ [reg32 (ST32 s₀) 200, reg32 (KS32 s₀) 640, below (E1 s₀) a] ++ [below (E1 s₀) b],
      Free p stack s₀ r := by
  intro r hr
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · rw [regST he]; exact st_free hn
  · rw [regKS he]; exact ks_free hn
  · exact stkb_free he (by have := he.st; omega_arith)
  · exact stkb_free he (by have := he.st; omega_arith)

theorem kframe {s₀ : State} (he : Ent p stack s₀) {a b : Nat} (ha : a ≤ 40) (hb : b ≤ 40) {m m' : Mem}
    (fr : Frame ([reg32 (ST32 s₀) 200, reg32 (KS32 s₀) 640, below (E1 s₀) a] ++ [below (E1 s₀) b]) m m') :
    Frame [⟨ST s₀, 200⟩, ⟨KS s₀, 640⟩, below (E1 s₀) 40] m m' := by
  refine fr.sub fun r hr => ?_
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · rw [regST he]; exact ⟨_, List.mem_cons_self .., fun _ h => h⟩
  · rw [regKS he]; exact ⟨_, by simp, fun _ h => h⟩
  · exact ⟨_, by simp, below_sub ha (e40 he)⟩
  · exact ⟨_, by simp, below_sub hb (e40 he)⟩

/-- A call of `vg_keccak_absorb`, continuing the message at the position
`q s₀` with the `nl s₀` bytes at `dp s₀`. -/
theorem kabs_piece (hn : p.n ≤ 32) (src len pos : Arg) (dp : State → BitVec 32) (nl q : State → Nat)
    (hok : argsOk (absArgs src len pos) = true)
    (tt : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (setArgs (absArgs src len pos))) (.block [] 1024)).isSome =
      true)
    (hA : ∀ s₀ s, Ent p stack s₀ → A s₀ s → Ctx p stack s₀ s)
    (hv : ∀ s₀ s, Ent p stack s₀ → A s₀ s → argVal s src = dp s₀ ∧ argVal s len = BitVec.ofNat 32 (nl s₀) ∧
      argVal s pos = BitVec.ofNat 32 (q s₀))
    (hdn : ∀ s₀ s₀', Ent p stack s₀ → Ent p stack s₀' → SPub p s₀ s₀' → dp s₀ = dp s₀' ∧ nl s₀ = nl s₀' ∧
      q s₀ = q s₀')
    (hb : ∀ s₀, Ent p stack s₀ → q s₀ < 136 ∧ nl s₀ < 2 ^ 32 ∧ (dp s₀).toNat + nl s₀ ≤ 2 ^ 32 ∧
      Within ⟨(dp s₀).setWidth 64, nl s₀⟩ (s₀.rd ++ frameR s₀ :: s₀.wr) ∧
      Region.Disjoint ⟨(dp s₀).setWidth 64, nl s₀⟩ ⟨ST s₀, 200⟩ ∧
      Region.Disjoint ⟨(dp s₀).setWidth 64, nl s₀⟩ ⟨KS s₀, 640⟩ ∧
      (STK stack s₀).Disjoint ⟨(dp s₀).setWidth 64, nl s₀⟩)
    (hQ : ∀ s₀ s s', Ent p stack s₀ → A s₀ s → Ctx p stack s₀ s' →
      Frame [⟨ST s₀, 200⟩, ⟨KS s₀, 640⟩, below (E1 s₀) 40] s.mem s'.mem →
      (∀ msg, Repr s.mem (ST s₀) 136 msg → q s₀ = msg.length % 136 →
        Repr s'.mem (ST s₀) 136 (msg ++ bytesAt s.mem ((dp s₀).setWidth 64) (nl s₀))) →
      (s'.gpr .eax).toNat = (q s₀ + nl s₀) % 136 → B s₀ s') :
    Piece (Ent p stack) (SPub p) A B (kabs src len pos) := by
  obtain hargs : ∀ s₀ s s₁, Ent p stack s₀ → A s₀ s → SetPost (absArgs src len pos) s s₁ →
      AbsArgs s₁ (ST32 s₀) (dp s₀) (KS32 s₀) 136 (q s₀) (nl s₀) := by
    intro s₀ s s₁ h₀ ha hs
    obtain hc := hA s₀ s h₀ ha
    obtain ⟨v₁, v₂, v₃⟩ := hv s₀ s h₀ ha
    obtain e2 := hs.1 (.edx, pos) (by simp)
    obtain e0 := hs.1 (.eax, .scr Layout.oStream) (by simp)
    obtain e1 := hs.1 (.ecx, .imm 136) (by simp)
    obtain e3 := hs.1 (.esi, src) (by simp)
    obtain e4 := hs.1 (.edi, len) (by simp)
    obtain e5 := hs.1 (.ebp, .scr Impl.SlhDsa.X86.Shake.oKs) (by simp)
    simp only [argVal, hc.ebx] at e0 e1 e5
    rw [v₃] at e2
    rw [v₁] at e3
    rw [v₂] at e4
    exact ⟨e0, e1, e2, e3, e4, e5⟩
  have := argsRet_piece (B := B) (rs := rs6) (c := Impl.Sha3.X86.Stream.absorb) (n := "vg_keccak_absorb_scratch") Proof.Sha3.X86.Stream.Absorb.absorb_verified.1
    Proof.Sha3.X86.Stream.Absorb.absorb_verified.2.1 absorb_nosp (by decide) (by decide) tt hA hok
    (fun s₀ => [reg32 (dp s₀) (nl s₀)])
    (fun s₀ => [reg32 (ST32 s₀) 200, reg32 (KS32 s₀) 640, below (E1 s₀) 24])
    (fun s₀ s₀' h₀ h₀' hq => ?_) (fun s₀ h₀ => ?_) (fun s₀ s s₁ h₀ ha hs => ?_)
    (fun s₀ s₀' s s' s₁ s₁' h₀ h₀' hq ha ha' hs hs' => ?_) (fun s₀ s s₁ s' h₀ ha hs e₁ e₂ e₃ fr post => ?_)
  · exact this
  · obtain ⟨d₁, d₂, -⟩ := hdn s₀ s₀' h₀ h₀' hq
    refine ⟨by rw [d₁, d₂], ?_⟩
    simp only [ST32, KS32, E1, E0, hq.esp, hq.args 7 (by decide)]
  · have := e40 h₀
    rw [absorb_stack]; simp only [List.length_cons, List.length_nil]; omega_using [this]
  · obtain hc := hA s₀ s h₀ ha
    obtain hc1 := SetPost.ctx hok hs hc
    obtain ⟨hql, hnl, hfit, hin, dS, dK, kD⟩ := hb s₀ h₀
    refine absorb_pre hc1.esp (hargs s₀ s s₁ h₀ ha hs) (kbufs h₀) hfit (by rw [regST h₀]; exact dS)
      (by rw [regKS h₀]; exact dK) (kD.sub_left (kb_stk h₀ (by have := h₀.st; omega_arith))) (by decide) hql hnl
      (by rw [hc1.rd, hc1.wr]; exact hin) (by rw [regST h₀]; exact withinScr hc1 h₀ (by decide))
      (by rw [regKS h₀]; exact withinScr hc1 h₀ (by decide))
  · have a := hargs s₀ s s₁ h₀ ha hs
    obtain a' := hargs s₀' s' s₁' h₀' ha' hs'
    obtain ⟨d₁, d₂, d₃⟩ := hdn s₀ s₀' h₀ h₀' hq
    rw [← d₁, ← d₂, ← d₃, show ST32 s₀' = ST32 s₀ by simp only [ST32, hq.args 7 (by decide)],
      show KS32 s₀' = KS32 s₀ by simp only [KS32, hq.args 7 (by decide)]] at a'
    obtain hsp : s₁.gpr .esp = s₁'.gpr .esp := by
      rw [hs.esp hok, hs'.esp hok, (hA s₀ s h₀ ha).esp, (hA s₀' s' h₀' ha').esp, E1, E1, E0, E0, hq.esp]
    obtain hE : 40 ≤ (s₁.gpr .esp).toNat := by
      rw [hs.esp hok, (hA s₀ s h₀ ha).esp]; exact e40 h₀
    exact args6_eq hE hsp (absArgs_eq a a') _ _
  · obtain hc := hA s₀ s h₀ ha
    obtain hc1 := SetPost.ctx hok hs hc
    obtain a := hargs s₀ s s₁ h₀ ha hs
    obtain ⟨hql, hnl, -, -, -, -, kD⟩ := hb s₀ h₀
    have hsp : s₁.gpr .esp = E1 s₀ := hc1.esp
    obtain hE := e40 h₀
    rw [absorb_stack, hsp] at fr
    obtain ⟨s₂, m₂, g₂, post⟩ := post
    refine hQ s₀ s s' h₀ ha (hc1.keep h₀ hn e₁ e₂ (e₃ .esp (by decide)) (e₃ .ebx (by decide)) fr
      (kfree h₀ hn (a := 24) (by decide) (by decide))) (by rw [← hs.2.mem]; exact kframe h₀ (a := 24) (by decide) (by decide) fr)
      (fun msg hm hp => ?_) ?_
    · have := absorb_post hsp a hE hnl (by decide) (by omega_using [hql])
        (kbufs h₀).bS
        (kD.sub_left (kb_stk h₀ (by have := h₀.st; omega_arith))) (s := s₁) (E := E1 s₀) ⟨s₂, m₂, post⟩ msg
        (by rw [hs.2.mem, scr_ea h₀ (by decide)]; exact hm) hp
      rwa [hs.2.mem, scr_ea h₀ (by decide)] at this
    · rw [← g₂]; exact absorb_eax hsp a hE hnl (by omega_using [hql]) post

/-! ## Padding -/

/-- The arguments of a call of `vg_keccak_pad`. -/
abbrev padArgs (pos : Arg) : List (Reg × Arg) :=
  [(.edx, pos), (.eax, .scr Layout.oStream), (.ecx, .imm 136), (.esi, .imm 0x1f),
    (.edi, .scr Impl.SlhDsa.X86.Shake.oKs)]

/-- A call of `vg_keccak_pad` at the position `q s₀`, with the suffix of SHAKE. -/
theorem kpad_piece (hn : p.n ≤ 32) (pos : Arg) (q : State → Nat) (hok : argsOk (padArgs pos) = true)
    (tt : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (setArgs (padArgs pos))) (.block [] 1024)).isSome = true)
    (hA : ∀ s₀ s, Ent p stack s₀ → A s₀ s → Ctx p stack s₀ s)
    (hv : ∀ s₀ s, Ent p stack s₀ → A s₀ s → argVal s pos = BitVec.ofNat 32 (q s₀))
    (hdn : ∀ s₀ s₀', Ent p stack s₀ → Ent p stack s₀' → SPub p s₀ s₀' → q s₀ = q s₀')
    (hb : ∀ s₀, Ent p stack s₀ → q s₀ < 136)
    (hQ : ∀ s₀ s s', Ent p stack s₀ → A s₀ s → Ctx p stack s₀ s' →
      Frame [⟨ST s₀, 200⟩, ⟨KS s₀, 640⟩, below (E1 s₀) 40] s.mem s'.mem →
      (∀ msg, Repr s.mem (ST s₀) 136 msg → q s₀ = msg.length % 136 →
        stateAt s'.mem (ST s₀) = absorb 136 (pad 136 Spec.Sha3.shakeSuffix msg)) → B s₀ s') :
    Piece (Ent p stack) (SPub p) A B (kpad pos) := by
  obtain hargs : ∀ s₀ s s₁, Ent p stack s₀ → A s₀ s → SetPost (padArgs pos) s s₁ →
      PadArgs s₁ (ST32 s₀) (KS32 s₀) 136 (q s₀) 0x1f := by
    intro s₀ s s₁ h₀ ha hs
    obtain hc := hA s₀ s h₀ ha
    obtain e2 := hs.1 (.edx, pos) (by simp)
    obtain e0 := hs.1 (.eax, .scr Layout.oStream) (by simp)
    obtain e1 := hs.1 (.ecx, .imm 136) (by simp)
    obtain e3 := hs.1 (.esi, .imm 0x1f) (by simp)
    obtain e4 := hs.1 (.edi, .scr Impl.SlhDsa.X86.Shake.oKs) (by simp)
    simp only [argVal, hc.ebx] at e0 e1 e3 e4
    rw [hv s₀ s h₀ ha] at e2
    exact ⟨e0, e1, e2, e3, e4⟩
  exact argsWith_piece (B := B) (n := "vg_keccak_pad_scratch") Proof.Sha3.X86.Stream.Pad.pad_verified.1
    Proof.Sha3.X86.Stream.Pad.pad_verified.2.1 pad_nosp (by decide) (by decide) tt hA hok
    (fun _ => []) (fun s₀ => [reg32 (ST32 s₀) 200, reg32 (KS32 s₀) 640, below (E1 s₀) 20])
    (fun s₀ s₀' h₀ h₀' hq => ⟨rfl, by simp only [ST32, KS32, E1, E0, hq.esp, hq.args 7 (by decide)]⟩)
    (fun s₀ h₀ => by
      have := e40 h₀
      rw [pad_stack]; simp only [List.length_cons, List.length_nil]; omega_using [this])
    (fun s₀ s s₁ h₀ ha hs => by
      obtain hc1 := SetPost.ctx hok hs (hA s₀ s h₀ ha)
      exact pad_pre hc1.esp (hargs s₀ s s₁ h₀ ha hs) (kbufs h₀) (by decide) (hb s₀ h₀)
        (by rw [regST h₀]; exact withinScr hc1 h₀ (by decide))
        (by rw [regKS h₀]; exact withinScr hc1 h₀ (by decide)))
    (fun s₀ s₀' s s' s₁ s₁' h₀ h₀' hq ha ha' hs hs' => by
      have a := hargs s₀ s s₁ h₀ ha hs
      obtain a' := hargs s₀' s' s₁' h₀' ha' hs'
      rw [← hdn s₀ s₀' h₀ h₀' hq, show ST32 s₀' = ST32 s₀ by simp only [ST32, hq.args 7 (by decide)],
        show KS32 s₀' = KS32 s₀ by simp only [KS32, hq.args 7 (by decide)]] at a'
      obtain hsp : s₁.gpr .esp = s₁'.gpr .esp := by
        rw [hs.esp hok, hs'.esp hok, (hA s₀ s h₀ ha).esp, (hA s₀' s' h₀' ha').esp, E1, E1, E0, E0, hq.esp]
      obtain hE : 40 ≤ (s₁.gpr .esp).toNat := by
        rw [hs.esp hok, (hA s₀ s h₀ ha).esp]; exact e40 h₀
      exact args5_eq hE hsp (padArgs_eq a a') _ _)
    (fun s₀ s s₁ s' h₀ ha hs e₁ e₂ e₃ fr post => by
      obtain hc1 := SetPost.ctx hok hs (hA s₀ s h₀ ha)
      obtain a := hargs s₀ s s₁ h₀ ha hs
      have hsp : s₁.gpr .esp = E1 s₀ := hc1.esp
      obtain hE := e40 h₀
      rw [pad_stack, hsp] at fr
      obtain ⟨s₂, m₂, post⟩ := post
      refine hQ s₀ s s' h₀ ha (hc1.keep h₀ hn e₁ e₂ (e₃ .esp (by decide)) (e₃ .ebx (by decide)) fr
        (kfree h₀ hn (a := 20) (by decide) (by decide))) (by rw [← hs.2.mem]; exact kframe h₀ (a := 20) (by decide) (by decide) fr)
        fun msg hm hp => ?_
      have := pad_post hsp a hE (by decide) (by have := hb s₀ h₀; omega_using [this])
        (kbufs h₀).bS (s := s₁) (E := E1 s₀) ⟨s₂, m₂, post⟩ msg
        (by rw [hs.2.mem, scr_ea h₀ (by decide)]; exact hm) hp
      rw [scr_ea h₀ (by decide)] at this
      rw [this]; rfl)

/-! ## Squeezing -/

/-- The arguments of a call of `vg_keccak_squeeze`. -/
abbrev sqzArgs (dst : Arg) (len : Nat) : List (Reg × Arg) :=
  [(.eax, .scr Layout.oStream), (.ecx, .imm 136), (.edx, .imm 0), (.esi, dst), (.edi, .imm len),
    (.ebp, .scr Impl.SlhDsa.X86.Shake.oKs)]

/-- A call of `vg_keccak_squeeze`, of `len` bytes to `op s₀`. -/
theorem ksqz_piece (hn : p.n ≤ 32) (dst : Arg) (len : Nat) (op : State → BitVec 32) (hlen : len < 2 ^ 32)
    (hok : argsOk (sqzArgs dst len) = true)
    (tt : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (setArgs (sqzArgs dst len))) (.block [] 1024)).isSome =
      true)
    (hA : ∀ s₀ s, Ent p stack s₀ → A s₀ s → Ctx p stack s₀ s)
    (hv : ∀ s₀ s, Ent p stack s₀ → A s₀ s → argVal s dst = op s₀)
    (hdn : ∀ s₀ s₀', Ent p stack s₀ → Ent p stack s₀' → SPub p s₀ s₀' → op s₀ = op s₀')
    (hb : ∀ s₀, Ent p stack s₀ → (op s₀).toNat + len ≤ 2 ^ 32 ∧
      Within ⟨(op s₀).setWidth 64, len⟩ (frameR s₀ :: s₀.wr) ∧ Free p stack s₀ ⟨(op s₀).setWidth 64, len⟩ ∧
      Region.Disjoint ⟨ST s₀, 200⟩ ⟨(op s₀).setWidth 64, len⟩ ∧
      Region.Disjoint ⟨(op s₀).setWidth 64, len⟩ ⟨KS s₀, 640⟩ ∧
      (STK stack s₀).Disjoint ⟨(op s₀).setWidth 64, len⟩)
    (hQ : ∀ s₀ s s', Ent p stack s₀ → A s₀ s → Ctx p stack s₀ s' →
      Frame [⟨ST s₀, 200⟩, ⟨KS s₀, 640⟩, below (E1 s₀) 40, ⟨(op s₀).setWidth 64, len⟩] s.mem s'.mem →
      bytesAt s'.mem ((op s₀).setWidth 64) len = squeezeFrom 136 (stateAt s.mem (ST s₀)) 0 len → B s₀ s') :
    Piece (Ent p stack) (SPub p) A B (ksqz dst len) := by
  obtain hargs : ∀ s₀ s s₁, Ent p stack s₀ → A s₀ s → SetPost (sqzArgs dst len) s s₁ →
      AbsArgs s₁ (ST32 s₀) (op s₀) (KS32 s₀) 136 0 len := by
    intro s₀ s s₁ h₀ ha hs
    obtain hc := hA s₀ s h₀ ha
    obtain e0 := hs.1 (.eax, .scr Layout.oStream) (by simp)
    obtain e1 := hs.1 (.ecx, .imm 136) (by simp)
    obtain e2 := hs.1 (.edx, .imm 0) (by simp)
    obtain e3 := hs.1 (.esi, dst) (by simp)
    obtain e4 := hs.1 (.edi, .imm len) (by simp)
    obtain e5 := hs.1 (.ebp, .scr Impl.SlhDsa.X86.Shake.oKs) (by simp)
    simp only [argVal, hc.ebx] at e0 e1 e2 e4 e5
    rw [hv s₀ s h₀ ha] at e3
    exact ⟨e0, e1, e2, e3, e4, e5⟩
  exact argsWith_piece (B := B) (n := "vg_keccak_squeeze_scratch") Proof.Sha3.X86.Stream.Squeeze.squeeze_verified.1
    Proof.Sha3.X86.Stream.Squeeze.squeeze_verified.2.1 squeeze_nosp (by decide) (by decide) tt hA hok
    (fun _ => [])
    (fun s₀ => [reg32 (ST32 s₀) 200, reg32 (op s₀) len, reg32 (KS32 s₀) 640, below (E1 s₀) 24])
    (fun s₀ s₀' h₀ h₀' hq => ⟨rfl, by simp only [ST32, KS32, E1, E0, hq.esp, hq.args 7 (by decide),
      hdn s₀ s₀' h₀ h₀' hq]⟩)
    (fun s₀ h₀ => by
      have := e40 h₀
      rw [squeeze_stack]; simp only [List.length_cons, List.length_nil]; omega_using [this])
    (fun s₀ s s₁ h₀ ha hs => by
      obtain hc1 := SetPost.ctx hok hs (hA s₀ s h₀ ha)
      obtain ⟨fO, wO, -, dSO, dOK, kO⟩ := hb s₀ h₀
      exact squeeze_pre hc1.esp (hargs s₀ s s₁ h₀ ha hs) (kbufs h₀) fO (by rw [regST h₀]; exact dSO)
        (by rw [regKS h₀]; exact dOK) (kO.sub_left (kb_stk h₀ (by have := h₀.st; omega_arith))) (by decide)
        (by decide) hlen (by rw [regST h₀]; exact withinScr hc1 h₀ (by decide)) (by rw [hc1.wr]; exact wO)
        (by rw [regKS h₀]; exact withinScr hc1 h₀ (by decide)))
    (fun s₀ s₀' s s' s₁ s₁' h₀ h₀' hq ha ha' hs hs' => by
      have a := hargs s₀ s s₁ h₀ ha hs
      obtain a' := hargs s₀' s' s₁' h₀' ha' hs'
      rw [← hdn s₀ s₀' h₀ h₀' hq, show ST32 s₀' = ST32 s₀ by simp only [ST32, hq.args 7 (by decide)],
        show KS32 s₀' = KS32 s₀ by simp only [KS32, hq.args 7 (by decide)]] at a'
      obtain hsp : s₁.gpr .esp = s₁'.gpr .esp := by
        rw [hs.esp hok, hs'.esp hok, (hA s₀ s h₀ ha).esp, (hA s₀' s' h₀' ha').esp, E1, E1, E0, E0, hq.esp]
      obtain hE : 40 ≤ (s₁.gpr .esp).toNat := by
        rw [hs.esp hok, (hA s₀ s h₀ ha).esp]; exact e40 h₀
      exact args6_eq hE hsp (absArgs_eq a a') _ _)
    (fun s₀ s s₁ s' h₀ ha hs e₁ e₂ e₃ fr post => by
      obtain hc1 := SetPost.ctx hok hs (hA s₀ s h₀ ha)
      obtain a := hargs s₀ s s₁ h₀ ha hs
      obtain ⟨-, -, fO, -, -, kO⟩ := hb s₀ h₀
      have hsp : s₁.gpr .esp = E1 s₀ := hc1.esp
      obtain hE := e40 h₀
      rw [squeeze_stack, hsp] at fr
      have fr' : Frame [⟨ST s₀, 200⟩, ⟨KS s₀, 640⟩, below (E1 s₀) 40, ⟨(op s₀).setWidth 64, len⟩] s₁.mem s'.mem := by
        refine fr.sub fun r hr => ?_
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · rw [regST h₀]; exact ⟨_, List.mem_cons_self .., fun _ h => h⟩
        · exact ⟨_, by simp, fun _ h => h⟩
        · rw [regKS h₀]; exact ⟨_, by simp, fun _ h => h⟩
        · exact ⟨_, by simp, below_sub (by decide) hE⟩
        · exact ⟨_, by simp, fun _ h => h⟩
      obtain ⟨s₂, m₂, post⟩ := post
      refine hQ s₀ s s' h₀ ha (hc1.keep h₀ hn e₁ e₂ (e₃ .esp (by decide)) (e₃ .ebx (by decide)) fr' fun r hr => ?_)
        (by rw [← hs.2.mem]; exact fr') ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact st_free hn
        · exact ks_free hn
        · exact stkb_free h₀ (by have := h₀.st; omega_arith)
        · exact fO
      · have := (squeeze_post hsp a hE hlen (by decide) (by decide)
          (kbufs h₀).bS
          (kO.sub_left (kb_stk h₀ (by have := h₀.st; omega_arith))) (s := s₁) (E := E1 s₀)
          ⟨s₂, m₂, post⟩).1
        rw [scr_ea h₀ (by decide), hs.2.mem] at this
        exact this)

end

end VG.Proof.SlhDsa.X86.Sign
