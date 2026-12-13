module

public import VerifiedGarbage.Proof.Bignum.RISCV64.PubCorrect
public import VerifiedGarbage.Proof.Rsa.RISCV64.PrivPreCall
import VerifiedGarbage.Proof.Bignum.RISCV64.PreLoad
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
public meta import VerifiedGarbage.Proof.Bignum.RISCV64.Run

/-!
# `vg_rsa_private_checked` on RISC-V: the call of `vg_rsa_public_precomputed_checked`

Its arguments (`pubArgs_ok`, into `AtPubC`), then the call by the callee's
contract on its registers and stack (`Pub.fnContract`, `Pub.fn_correct`):
`m^e mod n` into `out` (`pubCall_ok`).
-/

@[expose] public section

namespace VG.Proof.Rsa.RISCV64.Priv

variable {pc : Bool}

open VG VG.RISCV64 VG.Impl.Rsa.RISCV64.Priv VG.RISCV64.RegUpd

/-- Words of a region apart from what changed. -/
theorem words_of_frame {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {p : Addr} {n : Nat}
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨p, 8 * n⟩ r) (hl : 8 * n ≤ 2 ^ 64) :
    Spec.Rsa.wordsAt m' p n = Spec.Rsa.wordsAt m p n := by
  simp only [Spec.Rsa.wordsAt]
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.mp hi
  exact hf.readW (Offset.contains_base p (by omega_using [hi]) (by omega_using [hl, hi])) hd (by decide)

/-- At the call of `vg_rsa_public_precomputed_checked`. -/
structure AtPubC (pc : Bool) (s u : State) : Prop extends Mid s u where
  crt : crtOutM s u
  pre : preW pc s u.mem
  a0 : u.gpr .a0 = s.gpr .a0
  a1 : u.gpr .a1 = s.gpr .a3
  a2 : u.gpr .a2 = fb s + BitVec.ofNat 64 oPre
  a3 : u.gpr .a3 = BitVec.ofNat 64 (Spec.Rsa.precomputedWords (s.gpr .a3).toNat)
  a4 : u.gpr .a4 = s.gpr .a4
  a5 : u.gpr .a5 = s.gpr .a5
  a6 : u.gpr .a6 = fb s + BitVec.ofNat 64 oM
  a7 : u.gpr .a7 = s.gpr .a3
  psa0 : u.mem.readW (fb s + BitVec.ofNat 64 0) 64 = stackArg s 10
  psa1 : u.mem.readW (fb s + BitVec.ofNat 64 8) 64 = stackArg s 11

/-- `pubArgs` up to `argBase`. -/
abbrev pub1 : List Instr :=
  [.addSp .t0 0, mov .a0 .s1, mov .a1 .s3, .addi .a2 .t0 oPre] ++ preLen .a3 ++
    [mov .a4 .s4, mov .a5 .s5, .addi .a6 .t0 oM, mov .a7 .s3]

abbrev pub2 : List Instr :=
  [.load .d .t1 .t6 80, .store .d .t1 .t0 0, .load .d .t1 .t6 88, .store .d .t1 .t0 8]

theorem pubArgs_eq : pubArgs = pub1 ++ (argBase ++ pub2) := by
  simp only [pubArgs, List.append_assoc]

theorem pub1_ok {s t : State} (h : PreP pc s) (A : AtPub pc s t) :
    WP isa (.block pub1) t fun w =>
      (w.gpr .t0 = fb s ∧ w.gpr .a0 = s.gpr .a0 ∧ w.gpr .a1 = s.gpr .a3 ∧
        w.gpr .a2 = fb s + BitVec.ofNat 64 oPre ∧
        w.gpr .a3 = BitVec.ofNat 64 (Spec.Rsa.precomputedWords (s.gpr .a3).toNat) ∧
        w.gpr .a4 = s.gpr .a4 ∧ w.gpr .a5 = s.gpr .a5 ∧ w.gpr .a6 = fb s + BitVec.ofNat 64 oM ∧
        w.gpr .a7 = s.gpr .a3 ∧ w.mem = t.mem) ∧
      Keep [.t0, .a0, .a1, .a2, .a3, .a4, .a5, .a6, .a7] t w := by
  refine WP.keep _ ?_ (by rfl) (by rfl)
  brun [pub1, exec_addSp, A.sp, BitVec.add_zero, oPre, oM, preLen, mov, A.s1, A.s3, A.s4, A.s5, preLen_val h.k2]

theorem pub2_ok {s x : State} (h : PreP pc s) (hrd : x.rd = s.rd) (hwr : x.wr = kR s :: s.wr)
    (hm : Frame [kR s, sR s] s.mem x.mem) (h0 : x.gpr .t0 = fb s) (h6 : x.gpr .t6 = s.sp) :
    WP isa (.block pub2) x fun u =>
      u.mem = (x.mem.writeW (fb s + BitVec.ofNat 64 0) (stackArg s 10)).writeW (fb s + BitVec.ofNat 64 8)
        (stackArg s 11) ∧ Keep [.t1] x u := by
  have i0 : InRegions (x.rd ++ x.wr) (s.sp + BitVec.ofNat 64 80) 8 := arg_in h hrd (j := 10) (by decide)
  have i1 : InRegions (x.rd ++ x.wr) (s.sp + BitVec.ofNat 64 88) 8 := arg_in h hrd (j := 11) (by decide)
  have l0 : (s.sp + BitVec.ofNat 64 80).toNat % 8 = 0 := stackArgAddr_al h 10
  have l1 : (s.sp + BitVec.ofNat 64 88).toNat % 8 = 0 := stackArgAddr_al h 11
  have r0 : x.mem.readW (s.sp + BitVec.ofNat 64 80) 64 = stackArg s 10 := arg_read2 h hm (j := 10) (by decide)
  have r1 : (x.mem.writeW (fb s + BitVec.ofNat 64 0) (stackArg s 10)).readW (s.sp + BitVec.ofNat 64 88) 64 =
      stackArg s 11 := by
    have fw : Frame [⟨fb s + BitVec.ofNat 64 0, 8⟩] x.mem (x.mem.writeW (fb s + BitVec.ofNat 64 0) (stackArg s 10)) :=
      Frame.writeW (Frame.refl _ _) (List.mem_singleton_self _) _ (Region.contains_self _ _)
    have e : s.sp + BitVec.ofNat 64 88 = stackArgAddr s 11 := rfl
    rw [e, fw.readW (in_aR (j := 11) (by decide)) (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact (h.ka.sub_left (frame_sub s (by decide))).symm) (by decide)]
    exact arg_read2 h hm (j := 11) (by decide)
  have w0 : InRegions x.wr (fb s + BitVec.ofNat 64 0) 8 := by rw [hwr]; exact in_fr s _ (by decide)
  have w1 : InRegions x.wr (fb s + BitVec.ofNat 64 8) 8 := by rw [hwr]; exact in_fr s _ (by decide)
  have a0 : (fb s + BitVec.ofNat 64 0).toNat % 8 = 0 := fb_al8 h (by decide)
  have a1 : (fb s + BitVec.ofNat 64 8).toNat % 8 = 0 := fb_al8 h (by decide)
  refine WP.keep _ ?_ (by rfl) (by rfl)
  brun [pub2, h0, h6, i0, i1, l0, l1, r0, r1, w0, w1, a0, a1]

theorem pubArgs_ok {s t : State} (h : PreP pc s) (A : AtPub pc s t) :
    WP isa (.block pubArgs) t (AtPubC pc s) := by
  have hk := h.k2
  rw [pubArgs_eq, WP.block_append_iff]
  refine WP.mono (WP.rdwr (pub1_ok h A))
    fun w ⟨⟨⟨w0, wa0, wa1, wa2, wa3, wa4, wa5, wa6, wa7, wm⟩, kw⟩, wrd, wwr, wsp⟩ => ?_
  refine argBase_ok (s := s) (wsp.trans A.sp) fun x x6 kx xm xsp => ?_
  have xrd : x.rd = s.rd := kx.2.1.trans (wrd.trans A.rd)
  have xwr : x.wr = kR s :: s.wr := kx.2.2.trans (wwr.trans A.wr)
  have hmx : Frame [kR s, sR s] s.mem x.mem := by rw [xm, wm]; exact A.mem
  refine WP.mono (WP.rdwr (pub2_ok h xrd xwr hmx ((kx.gpr (by decide)).trans w0) x6))
    fun u ⟨⟨um, ku⟩, urd, uwr, usp⟩ => ?_
  have um' : u.mem = (t.mem.writeW (fb s + BitVec.ofNat 64 0) (stackArg s 10)).writeW
      (fb s + BitVec.ofNat 64 8) (stackArg s 11) := by rw [um, xm, wm]
  have hg : ∀ r ∈ preserved, u.gpr r = t.gpr r := fun r hr => by
    rw [ku.gpr (by revert r; decide), kx.gpr (by revert r; decide), kw.gpr (by revert r; decide)]
  have M1 : Mid s { u with mem := t.mem.writeW (fb s + BitVec.ofNat 64 0) (stackArg s 10) } :=
    A.store (.inr (by decide)) (by decide) _ hg (usp.trans (xsp.trans wsp)) (urd.trans (kx.2.1.trans wrd))
      (uwr.trans (kx.2.2.trans wwr)) rfl
  have M2 : Mid s u := M1.store (d := 8) (.inr (by decide)) (by decide) _ (fun _ _ => rfl) rfl rfl rfl um'
  have fw : Frame [⟨fb s + BitVec.ofNat 64 0, 8⟩, ⟨fb s + BitVec.ofNat 64 8, 8⟩] t.mem u.mem := by
    rw [um']
    exact Frame.writeW (Frame.writeW (Frame.refl [⟨fb s + BitVec.ofNat 64 0, 64 / 8⟩,
      ⟨fb s + BitVec.ofNat 64 8, 64 / 8⟩] t.mem) (List.mem_cons_self ..) _ (Region.contains_self _ _))
      (List.mem_cons_of_mem _ (List.mem_singleton_self _)) _ (Region.contains_self _ _)
  have ap : ∀ {d n : Nat}, 16 ≤ d → d + n ≤ 2 ^ 64 → ∀ r ∈ [(⟨fb s + BitVec.ofNat 64 0, 8⟩ : Region),
      ⟨fb s + BitVec.ofNat 64 8, 8⟩], Region.Disjoint ⟨fb s + BitVec.ofNat 64 d, n⟩ r := by
    intro d n hd hn r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact Offset.disjoint _ (.inr (by omega_using [hd])) hn (by decide)
    · exact Offset.disjoint _ (.inr (by omega_using [hd])) hn (by decide)
  have pwl := pw_le hk
  have gu : ∀ r ∈ ([.a0, .a1, .a2, .a3, .a4, .a5, .a6, .a7] : List Reg), u.gpr r = w.gpr r := fun r hr => by
    rw [ku.gpr (by revert r; decide), kx.gpr (by revert r; decide)]
  refine ⟨M2, ?_, ?_, (gu _ (by simp)).trans wa0, (gu _ (by simp)).trans wa1, (gu _ (by simp)).trans wa2,
    (gu _ (by simp)).trans wa3, (gu _ (by simp)).trans wa4, (gu _ (by simp)).trans wa5,
    (gu _ (by simp)).trans wa6, (gu _ (by simp)).trans wa7, ?_, ?_⟩
  · show Spec.Rsa.written _ _ _ _ _
    rw [fw.readW (Region.contains_self _ _) (ap (by decide) (by decide)) (by decide)]
    exact written_congr (bytes_of_frame (s := t) fw (ap (by decide) (by unfold oM; omega_using [hk])) (by omega_using [])) A.crt
  · show Spec.Rsa.wordsAt _ _ _ = _
    rw [words_of_frame fw (ap (by decide) (by unfold oPre; omega_using [pwl])) (by omega_using [pwl])]
    exact A.pre
  · rw [um', Mem.readW_writeW_sep (Offset.sep _ (.inl (by decide)) (by decide) (by decide)) (by decide),
      Mem.readW_writeW_self64]
  · rw [um', Mem.readW_writeW_self64]

/-- `out`, of `k` bytes. -/
abbrev outR (s : State) : Region := ⟨s.gpr .a0, (s.gpr .a3).toNat⟩

theorem outR_eq {s : State} (h : PreP pc s) : outR s = oR s := by simp only [outR, oR, h.h1]

/-- The stack arguments of the call. -/
abbrev psR (s : State) : Region := ⟨fb s + BitVec.ofNat 64 0, 16⟩

/-- The regions the call reads and writes. -/
abbrev pubRd (s : State) : List Region := [pwR s, eR s, mR s, psR s]

abbrev pubWr (s : State) : List Region := [outR s, sR s]

/-- The frame is apart from what the call writes. -/
theorem frame_pub {s : State} (h : PreP pc s) {d n : Nat} (hd : d + n ≤ frameBytes) {r : Region}
    (hr : r ∈ pubWr s) : Region.Disjoint ⟨fb s + BitVec.ofNat 64 d, n⟩ r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · rw [outR_eq h]; exact h.ko.sub_left (frame_sub s hd)
  · exact h.ks.sub_left (frame_sub s hd)

/-- `m^e mod n` in `out`, if `n`'s values are valid. -/
abbrev pubOut (pc : Bool) (s u : State) : Prop :=
  ∀ ws, Spec.Rsa.publicPrecompute (Spec.Rsa.bytesAt s.mem (s.gpr .a2) (s.gpr .a3).toNat) = some ws → preVal pc s = ws →
    Spec.Rsa.written u.mem (s.gpr .a0) (s.gpr .a3).toNat ((u.gpr .a0).setWidth 32)
      (Spec.Rsa.publicOpChecked (Spec.Rsa.bytesAt s.mem (s.gpr .a2) (s.gpr .a3).toNat)
        (Spec.Rsa.bytesAt s.mem (s.gpr .a4) (s.gpr .a5).toNat)
        (Spec.Rsa.bytesAt u.mem (fb s + BitVec.ofNat 64 oM) (s.gpr .a3).toNat))

/-- From the call of `vg_rsa_public_precomputed_checked` on: `Mid`, with
`out` written too. -/
structure Late (s u : State) : Prop where
  sp : u.sp = fb s
  rd : u.rd = s.rd
  wr : u.wr = kR s :: s.wr
  s1 : u.gpr .s1 = s.gpr .a0
  s2 : u.gpr .s2 = s.gpr .a2
  s3 : u.gpr .s3 = s.gpr .a3
  s4 : u.gpr .s4 = s.gpr .a4
  s5 : u.gpr .s5 = s.gpr .a5
  s6 : u.gpr .s6 = s.gpr .a6
  hi : ∀ r ∈ hiRegs, u.gpr r = s.gpr r
  mem : Frame [kR s, oR s, sR s] s.mem u.mem
  sv : Spill.Saved (fb s) s.gpr saved u.mem

/-- After the call of `vg_rsa_public_precomputed_checked`. -/
structure AtCmp (pc : Bool) (s u : State) : Prop extends Late s u where
  crt : crtOutM s u
  pub : pubOut pc s u

theorem pub_noFrames : Impl.Bignum.RISCV64.PublicChecked.publicChecked.noFrames = true := by decide +kernel

/-- The call's narrowed entry state. -/
abbrev pubEntry (s t : State) : State := t.callEntry.withRegions (pubRd s) (pubWr s)

theorem pub_pre {s t : State} (h : PreP pc s) (A : AtPubC pc s t) :
    Proof.Bignum.RISCV64.Pub.fnContract.pre (pubEntry s t) ∧ Covers (pubRd s ++ pubWr s) (t.rd ++ t.wr) ∧
      Covers (pubWr s) t.wr := by
  have hk := h.k2
  have pk := pwR_sub h
  have pwl := pw_le hk
  have mk := mR_sub h
  have fbt := fb_toNat h.sp1
  unfold frameBytes at fbt
  have hw : Covers (pubWr s) t.wr := by
    rw [A.wr, h.hwr, ← outR_eq h]
    exact Covers.of_mem fun r hr => by
      simp only [pubWr, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp
  have hc : Covers (pubRd s ++ pubWr s) (t.rd ++ t.wr) := by
    refine Covers.append_left (Covers.of_forall fun r hr => ?_) (Covers.right hw)
    rw [A.rd, A.wr, h.hrd]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact Covers.right (Covers.one (in_fr s _ (by unfold oPre frameBytes; omega_using [pwl])))
    · exact Covers.left (Covers.of_mem fun r hr => by rw [List.mem_singleton.mp hr]; simp)
    · exact Covers.right (Covers.one (in_fr s _ (by unfold oM frameBytes; omega_using [hk])))
    · exact Covers.right (Covers.one (in_fr s _ (by decide)))
  have g : ∀ r, r ∉ linkRegs → (pubEntry s t).gpr r = t.gpr r := fun r hr => State.callEntry_gpr t hr
  have hsp : (pubEntry s t).sp = fb s := A.sp
  have sa0 : stackArg (pubEntry s t) 0 = stackArg s 10 := by
    show t.mem.readW ((pubEntry s t).sp + _) 64 = _; rw [hsp]; exact A.psa0
  have sa1 : stackArg (pubEntry s t) 1 = stackArg s 11 := by
    show t.mem.readW ((pubEntry s t).sp + _) 64 = _; rw [hsp]; exact A.psa1
  have e6 : (BitVec.ofNat 64 (Spec.Rsa.precomputedWords (s.gpr .a3).toNat)).toNat =
      Spec.Rsa.precomputedWords (s.gpr .a3).toNat := by
    rw [BitVec.toNat_ofNat]; omega_using [pwl]
  have psk : Region.Sub (psR s) (kR s) := frame_sub s (by decide)
  refine ⟨?_, hc, hw⟩
  simp only [Proof.Bignum.RISCV64.Pub.fnContract, Proof.Bignum.RISCV64.Pub.stackArgs, stackArgAddr,
    g .a0 (by decide), g .a1 (by decide), g .a2 (by decide), g .a3 (by decide), g .a4 (by decide),
    g .a5 (by decide), g .a6 (by decide), g .a7 (by decide), A.a0, A.a1, A.a2, A.a3, A.a4, A.a5, A.a6, A.a7, e6,
    sa0, sa1, hsp, Nat.mul_zero, State.withRegions_rd, State.withRegions_wr]
  rw [show (⟨s.gpr .a0, (s.gpr .a3).toNat⟩ : Region) = oR s from outR_eq h]
  refine ⟨trivial, trivial, (h.ko.sub_left pk).symm, h.oe, (h.ko.sub_left mk).symm, h.os,
    (h.ko.sub_left psk).symm, h.ks.sub_left pk, h.es, h.ks.sub_left mk, (h.ks.sub_left psk).symm,
    h.h1 ▸ h.wo, ?_, h.we, ?_, h.ws, ⟨h.k1, h.k2⟩, trivial, trivial, h.e1, h.e2, ?_, fb_al8 h (by decide), h.al,
    fb_al h⟩
  · rw [Offset.toNat_add_ofNat]; unfold oPre at *; omega_using [pwl, fbt]
  · rw [Offset.toNat_add_ofNat]; unfold oM at *; omega_using [hk, fbt]
  · have := h.hs; have := h.k1; unfold Spec.Rsa.scratchWords at *
    unfold Spec.Rsa.publicScratchWords Spec.Rsa.modulusWords; omega_arith

theorem pubCall_ok {s t : State} (h : PreP pc s) (A : AtPubC pc s t) {Q : State → Prop}
    (hQ : ∀ u, AtCmp pc s u → Q u) : WP isa pubCall t Q := by
  have hk := h.k2
  have pwl := pw_le hk
  obtain ⟨hpre, hc, hw⟩ := pub_pre h A
  have g : ∀ r, r ∉ linkRegs → (pubEntry s t).gpr r = t.gpr r := fun r hr => State.callEntry_gpr t hr
  have e6 : (BitVec.ofNat 64 (Spec.Rsa.precomputedWords (s.gpr .a3).toNat)).toNat =
      Spec.Rsa.precomputedWords (s.gpr .a3).toNat := by
    rw [BitVec.toNat_ofNat]; omega_using [pwl]
  unfold pubCall
  refine WP.call (k := Proof.Bignum.RISCV64.Pub.fnContract) (rd := pubRd s) (wr := pubWr s)
    Proof.Bignum.RISCV64.Pub.fn_correct hpre hc hw
    (fun u hrd hwr hsp' hf hpres _ hpost => hQ u ?_) pub_noFrames
  have hp : ∀ r ∈ preserved, u.gpr r = t.gpr r := hpres
  have ft : Frame [kR s, oR s, sR s] s.mem u.mem := by
    refine ((A.mem.sub fun r hr => ?_).trans (hf.sub fun r hr => ?_))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨_, List.mem_cons_self .., fun _ h => h⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)), fun _ h => h⟩
    · simp only [pubWr, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [outR_eq h]; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), fun _ h => h⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)), fun _ h => h⟩
  have hm : Spec.Rsa.bytesAt u.mem (fb s + BitVec.ofNat 64 oM) (s.gpr .a3).toNat =
      Spec.Rsa.bytesAt t.mem (fb s + BitVec.ofNat 64 oM) (s.gpr .a3).toNat :=
    bytes_of_frame (s := t) hf (fun r hr => frame_pub h (by unfold oM frameBytes; omega_using [hk]) hr) (by omega_using [])
  refine ⟨⟨hsp'.trans A.sp, hrd.trans A.rd, hwr.trans A.wr, (hp _ (by decide)).trans A.s1,
    (hp _ (by decide)).trans A.s2, (hp _ (by decide)).trans A.s3, (hp _ (by decide)).trans A.s4,
    (hp _ (by decide)).trans A.s5, (hp _ (by decide)).trans A.s6,
    fun r hr => (hp r (by revert r; decide)).trans (A.hi r hr), ft, A.sv.frame hf fun p hp' r hr => frame_pub h (by
      have := saved_offs p hp'; unfold oSave frameBytes at *; omega_using [this]) hr⟩, ?_, ?_⟩
  · show Spec.Rsa.written _ _ _ _ _
    rw [hf.readW (Region.contains_self _ _) (fun r hr => frame_pub h (by decide) hr) (by decide)]
    exact written_congr hm A.crt
  · intro ws hw hv
    have he : Spec.Rsa.bytesAt t.mem (s.gpr .a4) (s.gpr .a5).toNat =
        Spec.Rsa.bytesAt s.mem (s.gpr .a4) (s.gpr .a5).toNat :=
      bytes_of_frame A.mem (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact h.ke.symm
        · exact h.es) (by have := h.we; omega_using [])
    simp only [Proof.Bignum.RISCV64.Pub.fnContract, g .a0 (by decide), g .a1 (by decide), g .a2 (by decide),
      g .a3 (by decide), g .a4 (by decide), g .a5 (by decide), g .a6 (by decide), A.a0, A.a1, A.a2, A.a3,
      A.a4, A.a5, A.a6, e6, State.withRegions_mem, State.withRegions_gpr, State.callEntry_mem, he] at hpost
    rw [hm]
    exact hpost _ (by simp [Spec.Rsa.bytesAt]) (by rw [A.pre, hv, hw])

end VG.Proof.Rsa.RISCV64.Priv

end

/-!
# `vg_rsa_private_checked` on RISC-V: the comparison

The public operation's status kept in the frame (`cmpArgs_ok`, into
`AtLoop`), then the comparison of `out` with the input (`compare_ok`): the
OR of their bytes' XORs (`cmpAcc`), zero exactly if they are equal.
-/

@[expose] public section

namespace VG.Proof.Rsa.RISCV64.Priv

variable {pc : Bool}

open VG VG.RISCV64 VG.Impl.Rsa.RISCV64.Priv VG.RISCV64.RegUpd

/-- `Late` is kept by a write of a word of the frame apart from the slots. -/
theorem Late.store {s t : State} (M : Late s t) {d : Nat} (hd : oRa + 8 ≤ d ∨ d + 8 ≤ oSave)
    (hd' : d + 8 ≤ frameBytes)
    (v : BitVec 64) {u : State} (hg : ∀ r ∈ preserved, u.gpr r = t.gpr r) (hsp : u.sp = t.sp)
    (hrd : u.rd = t.rd) (hwr : u.wr = t.wr) (hm : u.mem = t.mem.writeW (fb s + BitVec.ofNat 64 d) v) :
    Late s u := by
  have fw : Frame [⟨fb s + BitVec.ofNat 64 d, 8⟩] t.mem u.mem := by
    rw [hm]; exact Frame.writeW (Frame.refl _ _) (List.mem_singleton_self _) _ (Region.contains_self _ _)
  refine ⟨hsp.trans M.sp, hrd.trans M.rd, hwr.trans M.wr, (hg _ (by decide)).trans M.s1,
    (hg _ (by decide)).trans M.s2, (hg _ (by decide)).trans M.s3, (hg _ (by decide)).trans M.s4,
    (hg _ (by decide)).trans M.s5, (hg _ (by decide)).trans M.s6,
    fun r hr => (hg r (by revert r; decide)).trans (M.hi r hr), ?_,
    M.sv.frame fw fun p hp r hr => by
      rw [List.mem_singleton.mp hr]
      have := saved_offs p hp
      simp only [oSave, oRa] at this hd
      exact Offset.disjoint _ (by omega_using [hd, this]) (by unfold frameBytes at hd'; omega_using [this])
        (by unfold frameBytes at hd'; omega_using [hd'])⟩
  rw [hm]; exact M.mem.writeW (List.mem_cons_self ..) _ (frame_contains s hd')

/-- `m^e mod n` in `out` and the public operation's status kept in the
frame, if `n`'s values are valid. -/
abbrev pubOutM (pc : Bool) (s u : State) : Prop :=
  ∀ ws, Spec.Rsa.publicPrecompute (Spec.Rsa.bytesAt s.mem (s.gpr .a2) (s.gpr .a3).toNat) = some ws → preVal pc s = ws →
    Spec.Rsa.written u.mem (s.gpr .a0) (s.gpr .a3).toNat
      ((u.mem.readW (fb s + BitVec.ofNat 64 oEs) 64).setWidth 32)
      (Spec.Rsa.publicOpChecked (Spec.Rsa.bytesAt s.mem (s.gpr .a2) (s.gpr .a3).toNat)
        (Spec.Rsa.bytesAt s.mem (s.gpr .a4) (s.gpr .a5).toNat)
        (Spec.Rsa.bytesAt u.mem (fb s + BitVec.ofNat 64 oM) (s.gpr .a3).toNat))

/-- At the comparison. -/
structure AtLoop (pc : Bool) (s u : State) : Prop extends Late s u where
  crt : crtOutM s u
  pub : pubOutM pc s u
  t2 : u.gpr .t2 = s.gpr .a0
  t3 : u.gpr .t3 = s.gpr .a6
  t4 : u.gpr .t4 = 0
  t5 : u.gpr .t5 = s.gpr .a3

theorem cmpArgs_ok {s t : State} (h : PreP pc s) (A : AtCmp pc s t) :
    WP isa (.block cmpArgs) t (AtLoop pc s) := by
  have hk := h.k2
  have ho : InRegions t.wr (fb s + BitVec.ofNat 64 160) 8 := by
    rw [A.wr]; exact in_fr s _ (by decide)
  have hal : (fb s + BitVec.ofNat 64 160).toNat % 8 = 0 := fb_al8 h (by decide)
  refine WP.mono (WP.rdwr (WP.keep [.t0, .t2, .t3, .t4, .t5] (Q := fun u =>
    u.gpr .t2 = s.gpr .a0 ∧ u.gpr .t3 = s.gpr .a6 ∧ u.gpr .t4 = 0 ∧ u.gpr .t5 = s.gpr .a3 ∧
      u.mem = t.mem.writeW (fb s + BitVec.ofNat 64 oEs) (t.gpr .a0)) ?_ (by rfl) (by rfl)))
    fun u ⟨⟨⟨u2, u3, u4, u5, um⟩, k⟩, urd, uwr, usp⟩ => ?_
  · brun [cmpArgs, exec_addSp, A.sp, BitVec.add_zero, ho, hal, oEs, mov, A.s1, A.s6, A.s3,
      exec_li (d := .t4) (imm := 0) (by decide)]
    rfl
  · have fw : Frame [⟨fb s + BitVec.ofNat 64 oEs, 8⟩] t.mem u.mem := by
      rw [um]; exact Frame.writeW (Frame.refl _ _) (List.mem_singleton_self _) _ (Region.contains_self _ _)
    have ap : ∀ {d n : Nat}, (d + n ≤ oEs ∨ oEs + 8 ≤ d) → d + n ≤ 2 ^ 64 →
        ∀ r ∈ [(⟨fb s + BitVec.ofNat 64 oEs, 8⟩ : Region)], Region.Disjoint ⟨fb s + BitVec.ofNat 64 d, n⟩ r :=
      fun hd hn r hr => by
        rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ hd hn (by decide)
    have hm : Spec.Rsa.bytesAt u.mem (fb s + BitVec.ofNat 64 oM) (s.gpr .a3).toNat =
        Spec.Rsa.bytesAt t.mem (fb s + BitVec.ofNat 64 oM) (s.gpr .a3).toNat :=
      bytes_of_frame (s := t) fw (ap (.inr (by decide)) (by unfold oM; omega_using [hk])) (by omega_using [])
    have ho' : Spec.Rsa.bytesAt u.mem (s.gpr .a0) (s.gpr .a3).toNat =
        Spec.Rsa.bytesAt t.mem (s.gpr .a0) (s.gpr .a3).toNat :=
      bytes_of_frame (s := t) fw (fun r hr => by
        rw [List.mem_singleton.mp hr, show (⟨s.gpr .a0, (s.gpr .a3).toNat⟩ : Region) = oR s from outR_eq h]
        exact (h.ko.sub_left (frame_sub s (by decide))).symm) (by have := h.wo; rw [h.h1] at this; omega_using [])
    refine ⟨A.store (.inl (by decide)) (by decide) _ (fun r hr => k.gpr (by revert r; decide)) usp urd
      uwr um, ?_, ?_, u2, u3, u4, u5⟩
    · show Spec.Rsa.written _ _ _ _ _
      rw [fw.readW (Region.contains_self _ _) (ap (.inl (by decide)) (by decide)) (by decide)]
      exact written_congr hm A.crt
    · intro ws hw hv
      have := A.pub ws hw hv
      rw [← hm] at this
      rw [um, Mem.readW_writeW_self64, ← um]
      exact written_congr ho' this

/-- A byte, as `lbu` loads it. -/
abbrev zb (m : Mem) (a : Addr) : BitVec 64 := (m.read a 1).setWidth 64

/-- The OR of the XORs of the first `j` bytes at `a` and `b`. -/
def cmpAcc (m : Mem) (a b : Addr) : Nat → BitVec 64
  | 0 => 0
  | j + 1 => cmpAcc m a b j ||| (zb m (a + BitVec.ofNat 64 j) ^^^ zb m (b + BitVec.ofNat 64 j))

theorem zb_lt (m : Mem) (a : Addr) : (zb m a).toNat < 2 ^ 8 := by
  simp only [zb, BitVec.toNat_setWidth]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (m.read a 1).isLt

theorem cmpAcc_lt (m : Mem) (a b : Addr) (j : Nat) : (cmpAcc m a b j).toNat < 2 ^ 8 := by
  induction j with
  | zero => simp [cmpAcc]
  | succ j ih =>
    simp only [cmpAcc, BitVec.toNat_or, BitVec.toNat_xor]
    exact Nat.or_lt_two_pow ih (Nat.xor_lt_two_pow (zb_lt _ _) (zb_lt _ _))

theorem zb_xor_eq_zero (m : Mem) (a b : Addr) : zb m a ^^^ zb m b = 0#64 ↔ m a = m b := by
  rw [BitVec.xor_eq_zero_iff]
  constructor
  · intro h
    rw [← Proof.Bignum.RISCV64.read_one' m a, ← Proof.Bignum.RISCV64.read_one' m b]
    exact congrArg (BitVec.setWidth 8) h
  · intro h
    simp only [zb]
    congr 1
    show (m.read (a + 1) 0 ++ m a) = (m.read (b + 1) 0 ++ m b)
    rw [h]; simp only [Mem.read]

theorem cmpAcc_eq_zero (m : Mem) (a b : Addr) (j : Nat) :
    cmpAcc m a b j = 0#64 ↔ ∀ i < j, m (a + BitVec.ofNat 64 i) = m (b + BitVec.ofNat 64 i) := by
  induction j with
  | zero => simp [cmpAcc]
  | succ j ih =>
    rw [cmpAcc, BitVec.or_eq_zero_iff, ih, zb_xor_eq_zero]
    constructor
    · rintro ⟨h, h'⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact h i hi
      · exact h'
    · intro h; exact ⟨fun i hi => h i (by omega_using [hi]), h j (by omega_using [])⟩

theorem add_ofNat_one (p : Addr) (j : Nat) :
    p + BitVec.ofNat 64 j + BitVec.ofNat 64 1 = p + BitVec.ofNat 64 (j + 1) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

/-- The comparison: the OR of the XORs of `out`'s bytes and the input's in `t4`. -/
theorem compare_ok {s t : State} (h : PreP pc s) (A : AtLoop pc s t) :
    WP isa compare t fun u => u.gpr .t4 = cmpAcc t.mem (s.gpr .a0) (s.gpr .a6) (s.gpr .a3).toNat ∧
      u.mem = t.mem ∧ Keep [.a1, .a2, .t2, .t3, .t4, .t5] t u := by
  have hk := h.k2
  have hk1 := h.k1
  let Inv : Nat → State → Prop := fun j u =>
    u.gpr .t2 = s.gpr .a0 + BitVec.ofNat 64 j ∧ u.gpr .t3 = s.gpr .a6 + BitVec.ofNat 64 j ∧
      u.gpr .t4 = cmpAcc t.mem (s.gpr .a0) (s.gpr .a6) j ∧ u.mem = t.mem ∧
      Keep [.a1, .a2, .t2, .t3, .t4, .t5] t u
  refine WP.mono (Proof.Bignum.RISCV64.wp_countdown (N := (s.gpr .a3).toNat) (by omega_using []) (by omega_using [hk1]) Inv
    (fun j hj u ⟨u2, u3, u4, um, uk⟩ hc => ?_)
    ⟨by rw [A.t2]; simp, by rw [A.t3]; simp, A.t4, rfl, Keep.refl _ _⟩ (by rw [A.t5]; simp))
    fun u ⟨_, _, u4, um, uk⟩ => ⟨u4, um, uk⟩
  have io : InRegions (u.rd ++ u.wr) (s.gpr .a0 + BitVec.ofNat 64 j) 1 := by
    rw [uk.2.1, uk.2.2, A.wr, h.hwr]
    exact ⟨oR s, by simp, Offset.contains_base _ (by rw [h.h1]; omega_using [hj]) (by omega_using [hj])⟩
  have ii : InRegions (u.rd ++ u.wr) (s.gpr .a6 + BitVec.ofNat 64 j) 1 := by
    rw [uk.2.1, A.rd, h.hrd]
    exact ⟨iR s, by simp, Offset.contains_base _ (by rw [h.h7]; omega_using [hj]) (by omega_using [hj])⟩
  refine WP.mono (WP.keep [.a1, .a2, .t2, .t3, .t4, .t5] (Q := fun u' =>
    u'.gpr .t2 = s.gpr .a0 + BitVec.ofNat 64 (j + 1) ∧ u'.gpr .t3 = s.gpr .a6 + BitVec.ofNat 64 (j + 1) ∧
      u'.gpr .t4 = cmpAcc t.mem (s.gpr .a0) (s.gpr .a6) (j + 1) ∧ u'.mem = u.mem ∧
      u'.gpr .t5 = u.gpr .t5 - BitVec.ofNat 64 1) ?_ (by rfl) (by rfl)) fun u' ⟨⟨v2, v3, v4, vm, v5⟩, k⟩ =>
    ⟨⟨v2, v3, v4, vm.trans um, uk.trans k |>.mono fun r hr => (List.mem_append.mp hr).elim id id⟩, v5⟩
  brun [u2, u3, u4, um, io, ii, BitVec.add_zero, add_ofNat_one, cmpAcc]

end VG.Proof.Rsa.RISCV64.Priv
