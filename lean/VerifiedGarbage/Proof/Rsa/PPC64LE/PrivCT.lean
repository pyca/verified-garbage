module

public import VerifiedGarbage.Proof.Bignum.PPC64LE.MontCT
public import VerifiedGarbage.Proof.Rsa.Contract
public import VerifiedGarbage.Proof.Rsa.PPC64LE.PrivCorrect
public import VerifiedGarbage.Proof.Rsa.PrivCheck
import VerifiedGarbage.Proof.Bignum.PPC64LE.CrtCT
import VerifiedGarbage.Proof.Bignum.PPC64LE.CrtCorrect
import VerifiedGarbage.Proof.Bignum.PPC64LE.PreCT
import VerifiedGarbage.Proof.Bignum.PPC64LE.PubCT
import VerifiedGarbage.Proof.Bignum.PPC64LE.PubCorrect
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PPC64LE.Alloc
import VerifiedGarbage.Proof.Framework.PPC64LE.RelCT
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Rsa.PPC64LE.PrivTaint
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Sig
meta import VerifiedGarbage.Proof.Rsa.Contract

/-!
# `vg_rsa_private_checked_precomputed` on PPC64LE: `n`'s values from `pre`

The contract's precondition (`preP_ofP`): `PreP true`, and `PreX`, the facts
of `pre`. `preArgsP` and `preCopy` copy `pre`'s first `2 ⌈k / 8⌉` words to
the frame, where `vg_rsa_private_checked` has `n`'s computed values
(`step_true`).
-/

@[expose] public section

namespace VG.Proof.Rsa.PPC64LE.Priv

open VG VG.PPC64LE VG.Impl.Rsa.PPC64LE.Priv
open VG.Proof.Bignum.PPC64LE (Keep)

theorem stackArgs_fourteen (s : State) :
    List.map (stackArg s) (List.range 14) = [stackArg s 0, stackArg s 1, stackArg s 2, stackArg s 3,
      stackArg s 4, stackArg s 5, stackArg s 6, stackArg s 7, stackArg s 8, stackArg s 9, stackArg s 10,
      stackArg s 11, stackArg s 12, stackArg s 13] := rfl

/-- `pre` holds the key's precomputed values. -/
abbrev PreHyp (s : State) : Prop :=
  Spec.Rsa.privatePrecompute (Spec.Rsa.bytesAt s.mem (s.gpr .r5) (s.gpr .r6).toNat)
      (Spec.Rsa.bytesAt s.mem (stackArg s 0) (stackArg s 1).toNat)
      (Spec.Rsa.bytesAt s.mem (stackArg s 2) (stackArg s 3).toNat) =
    some (Spec.Rsa.wordsAt s.mem (stackArg s 12) (stackArg s 13).toNat)

/-- What `vg_rsa_private_checked_precomputed`'s precondition adds: `pre`'s facts. -/
structure PreX (s : State) : Prop where
  oP : (oR s).Disjoint (preR s)
  sP : (sR s).Disjoint (preR s)
  kP : (kR s).Disjoint (preR s)
  lP : (⟨s.sp + 16, 8⟩ : Region).Disjoint (preR s)
  wP : (stackArg s 12).toNat + (stackArg s 13).toNat * 8 ≤ 2 ^ 64
  pl : (stackArg s 13).toNat =
    Spec.Rsa.privatePrecomputedWords (s.gpr .r6).toNat (stackArg s 1).toNat (stackArg s 3).toNat
  sp3 : s.sp.toNat + 208 ≤ 2 ^ 64
  hyp : PreHyp s

theorem preP_ofP {s : State} (h : (Proof.Rsa.privateCheckedPrecomputedContract abi frameBytes).pre s) :
    PreP true s ∧ PreX s := by
  have e : frameBytes = 3327 + 1 := rfl
  rw [e] at h
  sig_pre [Proof.Rsa.privateCheckedPrecomputedContract, Proof.Rsa.privateCheckedPrecomputedSig,
    Proof.Rsa.privateCheckedSig, abi, argRegs, stackArgs_fourteen, List.append_eq, List.range, List.range.loop] at h
  sig_split h
  rename_i sp1 sp2 hrd hwr on oe oi op oq odp odq oqi os oP oa ns es is ps qs dps dqs qis sP sa ko kn ke ki kp
    kq kdp kdq kqi ks kP ka lo ln le li lp lq ldp ldq lqi ls lP la wo wn we wi wp wq wdp wdq wqi ws wP h_k1_k2 h4 h10 e1 e2 p1 p2 q1 q2 h5 h9 h7 hs hpl
  have hk := h
  obtain ⟨k1, k2⟩ := h_k1_k2
  exact ⟨⟨sp1, by omega_using [sp2], hrd, hwr, on, oe, oi, op, oq, odp, odq, oqi, os, oa, ns, es, is, ps, qs, dps, dqs, qis, sa,
    ko, kn, ke, ki, kp, kq, kdp, kdq, kqi, ks, ka, lo, ln, le, li, lp, lq, ldp, ldq, lqi, ls, la, wo, wn, we, wi, wp, wq, wdp, wdq, wqi, ws, k1, k2, h4, h10, e1,
    e2, p1, p2, q1, q2, h5, h9, h7, hs⟩, ⟨oP, sP, kP, lP, wP, hpl, by omega_using [sp2], hk⟩⟩

theorem pre_of_prePX {s : State} (h : PreP true s) (X : PreX s) :
    (Proof.Rsa.privateCheckedPrecomputedContract abi frameBytes).pre s := by
  obtain ⟨sp1, sp2, hrd, hwr, on, oe, oi, op, oq, odp, odq, oqi, os, oa, ns, es, is, ps, qs, dps, dqs, qis, sa,
    ko, kn, ke, ki, kp, kq, kdp, kdq, kqi, ks, ka, lo, ln, le, li, lp, lq, ldp, ldq, lqi, ls, la, wo, wn, we, wi, wp, wq, wdp, wdq, wqi, ws, k1, k2, h4, h10, e1,
    e2, p1, p2, q1, q2, h5, h9, h7, hs⟩ := h
  obtain ⟨oP, sP, kP, lP, wP, hpl, sp3, hk⟩ := X
  have e : frameBytes = 3327 + 1 := rfl
  rw [e]
  sig_pre [Proof.Rsa.privateCheckedPrecomputedContract, Proof.Rsa.privateCheckedPrecomputedSig,
    Proof.Rsa.privateCheckedSig, abi, argRegs, stackArgs_fourteen, List.append_eq, List.range, List.range.loop]
  exact ⟨sp1, by omega_using [sp3], hrd, hwr, on, oe, oi, op, oq, odp, odq, oqi, os, oP, oa, ns, es, is, ps, qs, dps, dqs, qis, sP,
    sa, ko, kn, ke, ki, kp, kq, kdp, kdq, kqi, ks, kP, ka, lo, ln, le, li, lp, lq, ldp, ldq, lqi, ls, lP, la, wo, wn, we, wi, wp, wq, wdp, wdq, wqi, ws, wP, ⟨k1, k2⟩,
    h4, h10, e1, e2, p1, p2, q1, q2, h5, h9, h7, hs, hpl, hk⟩

theorem in_aR14 {s : State} {j : Nat} (hj : j < 14) : (aR true s).Contains (stackArgAddr s j) 8 := by
  rw [stackArgAddr_eq s j]; exact Offset.contains_base _ (by simp only [↓reduceIte]; omega_using [hj]) (by omega_using [hj])

theorem arg_inP {s t : State} (h : PreP true s) (hrd : t.rd = s.rd) {j : Nat} (hj : j < 14) :
    InRegions (t.rd ++ t.wr) (fb s + BitVec.ofNat 64 (arg j)) 8 := by
  rw [← stackArgAddr_fb, hrd, h.hrd]
  exact ⟨aR true s, List.mem_append_left _ (by simp), in_aR14 hj⟩

theorem arg_read2P {s : State} (h : PreP true s) {m : Mem} (hm : Frame [kR s, sR s] s.mem m) {j : Nat}
    (hj : j < 14) : m.readW (fb s + BitVec.ofNat 64 (arg j)) 64 = stackArg s j := by
  rw [← stackArgAddr_fb]
  refine hm.readW (in_aR14 hj) (fun r hr => ?_) (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact h.ka.symm
  · exact h.sa.symm

/-- At the copy of `n`'s values from `pre`. -/
structure AtCopy (s u : State) : Prop extends Mid s u where
  crt : crtOutM s u
  r3 : u.gpr .r3 = stackArg s 12
  r4 : u.gpr .r4 = fb s + BitVec.ofNat 64 oPre
  r5 : u.gpr .r5 = BitVec.ofNat 64 (Spec.Rsa.precomputedWords (s.gpr .r6).toNat)

theorem preArgsP_ok {s t : State} (h : PreP true s) (M : Mid s t) (C : crtOut s t) :
    WP isa (.block preArgsP) t (AtCopy s) := by
  have hk := h.k2
  obtain e26 : t.gpr .r26 = BitVec.ofNat 64 (s.gpr .r6).toNat := M.r26.trans (gpr_ofNat _)
  obtain ho : InRegions t.wr (fb s + BitVec.ofNat 64 oSt) 8 := by
    rw [M.wr]; exact word_in (by decide) (by decide) _
  have rdm : t.rd = s.rd := M.rd
  obtain a12 : (t.mem.writeW (fb s + BitVec.ofNat 64 oSt) (t.gpr .r3)).readW
      (fb s + BitVec.ofNat 64 (arg 12)) 64 = stackArg s 12 := by
    rw [Mem.readW_writeW_sep (Offset.sep _ (.inr (by unfold oSt arg frameBytes; omega_arith))
      (by unfold arg frameBytes; omega_arith) (by decide)) (by decide)]
    exact arg_read2P h M.mem (by decide)
  obtain i12 := arg_inP h rdm (j := 12) (by decide)
  obtain c1 : oSt < 2 ^ 15 := by decide
  obtain c2 : oSt % 4 = 0 := by decide
  obtain c3 : oPre < 2 ^ 15 := by decide
  obtain c4 : arg 12 < 2 ^ 15 := by decide
  obtain c6 : arg 12 % 4 = 0 := by decide
  refine WP.mono (VG.Proof.Bignum.PPC64LE.WP.keep [.r12, .r3, .r4, .r5] (Q := fun u =>
    u.gpr .r3 = stackArg s 12 ∧ u.gpr .r4 = fb s + BitVec.ofNat 64 oPre ∧
      u.gpr .r5 = BitVec.ofNat 64 (Spec.Rsa.precomputedWords (s.gpr .r6).toNat) ∧
      u.mem = t.mem.writeW (fb s + BitVec.ofNat 64 oSt) (t.gpr .r3)) ?_ rfl) fun u ⟨⟨u3, u4, u5, um⟩, k⟩ => ?_
  · unfold preArgsP
    prun [exec_addSp0, M.sp, ho, c1, c2, c3, c4, c6, i12, a12, e26, preLen_val hk, M.r26,
      exec_addi (show Reg.r12 ≠ .r0 by decide) c3]
  · refine ⟨M.store (d := oSt) (.inl (by decide)) (by decide) _ (fun r hr => k.gpr r (by revert r; decide)) k.sp k.rd
      k.wr um, ?_, u3, u4, u5⟩
    obtain hb : Spec.Rsa.bytesAt u.mem (fb s + BitVec.ofNat 64 oM) (s.gpr .r6).toNat =
        Spec.Rsa.bytesAt t.mem (fb s + BitVec.ofNat 64 oM) (s.gpr .r6).toNat := by
      simp only [Spec.Rsa.bytesAt]
      refine List.map_congr_left fun i hi => ?_
      obtain hi := List.mem_range.mp hi
      rw [um]
      exact Frame.bytes (R := mR s) (Frame.writeW (Frame.refl [⟨fb s + BitVec.ofNat 64 oSt, 8⟩] t.mem)
        (List.mem_singleton_self _) _ (Region.contains_self _ _))
        (fun r hr => by
          rw [List.mem_singleton.mp hr]
          exact Offset.disjoint _ (.inr (by decide)) (by unfold oM; omega_arith) (by decide))
        (show (s.gpr .r6).toNat ≤ 2 ^ 64 by omega_arith) hi
    show Spec.Rsa.written _ _ _ _ _
    rw [um, Mem.readW_writeW_self64, ← um]
    exact written_congr hb C

theorem pw_le_pre {s : State} (X : PreX s) :
    Spec.Rsa.precomputedWords (s.gpr .r6).toNat ≤ (stackArg s 13).toNat := by
  rw [X.pl]; unfold Spec.Rsa.privatePrecomputedWords; omega_arith

/-- `crtOutM` through a write of a word of the frame above `m`. -/
theorem crtOutM_store {s t : State} (h : PreP true s) (C : crtOutM s t) {d : Nat} (hd : oM + 1024 ≤ d)
    (hd' : d + 8 ≤ frameBytes) (v : BitVec 64) {m : Mem} (hm : m = t.mem.writeW (fb s + BitVec.ofNat 64 d) v) :
    Spec.Rsa.written m (fb s + BitVec.ofNat 64 oM) (s.gpr .r6).toNat
      ((m.readW (fb s + BitVec.ofNat 64 oSt) 64).setWidth 32)
      (Spec.Rsa.privateCrt (Spec.Rsa.bytesAt s.mem (s.gpr .r5) (s.gpr .r6).toNat)
        (Spec.Rsa.bytesAt s.mem (s.gpr .r9) (s.gpr .r6).toNat)
        (Spec.Rsa.bytesAt s.mem (stackArg s 0) (stackArg s 1).toNat)
        (Spec.Rsa.bytesAt s.mem (stackArg s 2) (stackArg s 3).toNat)
        (Spec.Rsa.bytesAt s.mem (stackArg s 4) (stackArg s 1).toNat)
        (Spec.Rsa.bytesAt s.mem (stackArg s 6) (stackArg s 3).toNat)
        (Spec.Rsa.bytesAt s.mem (stackArg s 8) (stackArg s 1).toNat)) := by
  have hk := h.k2
  obtain fw : Frame [⟨fb s + BitVec.ofNat 64 d, 8⟩] t.mem m := by
    rw [hm]; exact Frame.writeW (Frame.refl _ _) (List.mem_singleton_self _) _ (Region.contains_self _ _)
  obtain hb : Spec.Rsa.bytesAt m (fb s + BitVec.ofNat 64 oM) (s.gpr .r6).toNat =
      Spec.Rsa.bytesAt t.mem (fb s + BitVec.ofNat 64 oM) (s.gpr .r6).toNat :=
    bytes_of_frame (s := t) fw (fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact Offset.disjoint _ (.inl (by unfold oM at *; omega_arith)) (by unfold oM; omega_arith)
        (by unfold frameBytes at hd'; omega_arith)) (by omega_arith)
  rw [fw.readW (Region.contains_self _ _) (fun r hr => by
    rw [List.mem_singleton.mp hr]
    exact Offset.disjoint _ (.inl (by unfold oSt oM at *; omega_arith)) (by decide)
      (by unfold frameBytes at hd'; omega_arith)) (by decide)]
  exact written_congr hb C

/-- The copy: `n`'s values, `pre`'s first words, in the frame. -/
theorem preCopy_ok {s t : State} (h : PreP true s) (X : PreX s) (A : AtCopy s t) :
    WP isa preCopy t (AtPub true s) := by
  obtain hk := h.k1; have hk' := h.k2
  have eP : oPre = 1272 := rfl
  obtain pwl := pw_le hk'
  obtain pwp := pw_le_pre X
  have wP := X.wP
  obtain pw1 : 1 ≤ Spec.Rsa.precomputedWords (s.gpr .r6).toNat := by
    unfold Spec.Rsa.precomputedWords Spec.Rsa.modulusWords; omega_arith
  obtain ⟨N, hN⟩ : ∃ N, Spec.Rsa.precomputedWords (s.gpr .r6).toNat = N := ⟨_, rfl⟩
  rw [hN] at pwl pwp pw1
  obtain hpre : preR s ∈ s.rd := by rw [h.hrd]; simp
  let Inv : Nat → State → Prop := fun i u =>
    Mid s u ∧ crtOutM s u ∧ u.gpr .r3 = stackArg s 12 + BitVec.ofNat 64 (8 * i) ∧
      u.gpr .r4 = fb s + BitVec.ofNat 64 (oPre + 8 * i) ∧
      ∀ j < i, u.mem.readW (fb s + BitVec.ofNat 64 (oPre + 8 * j)) 64 =
        s.mem.readW (stackArg s 12 + BitVec.ofNat 64 (8 * j)) 64
  refine WP.mono (VG.Proof.Bignum.PPC64LE.wp_countdown (N := N) (by omega_arith) (by omega_arith) Inv
    (fun i hi u ⟨M, C, j3, j4, jw⟩ _ => ?_)
    ⟨A.toMid, A.crt, by rw [A.r3, Nat.mul_zero, BitVec.add_zero], by rw [A.r4, Nat.mul_zero, Nat.add_zero],
      fun _ h => absurd h (Nat.not_lt_zero _)⟩ (by rw [A.r5, hN])) fun u ⟨M, C, _, _, jw⟩ => ?_
  · have hld : InRegions (u.rd ++ u.wr) (stackArg s 12 + BitVec.ofNat 64 (8 * i)) 8 :=
      ⟨preR s, List.mem_append_left _ (by rw [M.rd]; exact hpre),
        Offset.contains_base (stackArg s 12) (d := 8 * i) (n := 8) (k := (stackArg s 13).toNat * 8)
          (by omega_arith) (by omega_arith)⟩
    obtain hst : InRegions u.wr (fb s + BitVec.ofNat 64 (oPre + 8 * i)) 8 := by
      rw [M.wr]; exact in_fr s _ (by unfold oPre; omega_arith) (by unfold oPre frameBytes; omega_arith)
    obtain hv : u.mem.readW (stackArg s 12 + BitVec.ofNat 64 (8 * i)) 64 =
        s.mem.readW (stackArg s 12 + BitVec.ofNat 64 (8 * i)) 64 :=
      M.mem.readW (Offset.contains_base (stackArg s 12) (d := 8 * i) (n := 8) (k := (stackArg s 13).toNat * 8)
          (by omega_arith) (by omega_arith)) (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact X.kP.symm
        · exact X.sP.symm) (by decide)
    obtain c0 : (0 : Nat) < 2 ^ 15 ∧ 0 % 4 = 0 := by decide
    refine WP.mono (VG.Proof.Bignum.PPC64LE.WP.keep [.r0, .r3, .r4, .r5] (Q := fun u' =>
      u'.gpr .r3 = stackArg s 12 + BitVec.ofNat 64 (8 * (i + 1)) ∧
        u'.gpr .r4 = fb s + BitVec.ofNat 64 (oPre + 8 * (i + 1)) ∧
        u'.gpr .r5 = u.gpr .r5 - BitVec.ofNat 64 1 ∧
        u'.mem = u.mem.writeW (fb s + BitVec.ofNat 64 (oPre + 8 * i))
          (s.mem.readW (stackArg s 12 + BitVec.ofNat 64 (8 * i)) 64)) ?_ (by decide))
      fun u' ⟨⟨a3, a4, a5, am⟩, k⟩ => ⟨⟨?_, ?_, a3, a4, fun j hj => ?_⟩, a5⟩
    · prun [j3, j4, BitVec.add_zero, exec_load_d (show Reg.r3 ≠ .r0 by decide) c0 (by rw [j3, BitVec.add_zero]; exact hld),
        hv, exec_store_d (s := u.write .r0 (s.mem.readW (stackArg s 12 + BitVec.ofNat 64 (8 * i)) 64))
          (show Reg.r4 ≠ .r0 by decide) c0 (by
            simp only [VG.Proof.Bignum.PPC64LE.gpr_write, reduceCtorEq, ↓reduceIte, VG.Proof.Bignum.PPC64LE.wr_write, j4,
              BitVec.add_zero]; exact hst)]
      exact ⟨by rw [Mont.off, show 8 * (i + 1) = 8 * i + 8 by omega_using []],
        by rw [Mont.off, show oPre + 8 * (i + 1) = oPre + 8 * i + 8 by omega_using []]⟩
    · exact M.store (d := oPre + 8 * i) (.inl (by unfold oLr oPre; omega_arith)) (by unfold oPre frameBytes; omega_arith)
        _ (fun r hr => k.gpr r (by revert r; decide)) k.sp k.rd k.wr am
    · exact crtOutM_store h C (by unfold oM oPre; omega_arith) (by unfold oPre frameBytes; omega_arith) _ am
    · rw [am]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · rw [Mem.readW_writeW_sep (Offset.sep _ (by omega_arith) (by omega_arith) (by omega_arith)) (by decide), jw j hj]
      · exact Mem.readW_writeW_self64 _ _ _
  · refine ⟨M, C, ?_⟩
    show Spec.Rsa.wordsAt _ _ _ = (if true = true then _ else _)
    simp only [↓reduceIte, Spec.Rsa.wordsAt, hN]
    refine List.map_congr_left fun j hj => ?_
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact jw j (List.mem_range.mp hj)

theorem step_true (s : State) (h : PreP true s) (X : PreX s) : StepOk true s := fun _ _ _ M C hc =>
  WP.seq (WP.seq (WP.mono (preArgsP_ok h M C) fun _ A => WP.mono (preCopy_ok h X A) hc))

theorem wordsAt_take (m : Mem) (p : Addr) {n L : Nat} (h : n ≤ L) :
    Spec.Rsa.wordsAt m p n = (Spec.Rsa.wordsAt m p L).take n := by
  simp only [Spec.Rsa.wordsAt, ← List.map_take, List.take_range, Nat.min_eq_left h]

theorem publicPrecompute_length {nB : List Byte} {w : List (BitVec 64)}
    (h : Spec.Rsa.publicPrecompute nB = some w) : w.length = Spec.Rsa.precomputedWords nB.length := by
  unfold Spec.Rsa.publicPrecompute at h
  dsimp only at h
  split at h
  · cases h
    simp only [List.length_append, Spec.Rsa.toWords, List.length_map, List.length_range,
      Spec.Rsa.precomputedWords]; omega_using []
  · cases h

theorem preValOk_of {s : State} (X : PreX s) (hp : PreHyp s) : PreValOk true s := fun ws hw => by
  obtain hl : ws.length = Spec.Rsa.precomputedWords (s.gpr .r6).toNat := by
    rw [publicPrecompute_length hw, Proof.Rsa.bytesAt_length']
  have hpre := hp
  simp only [PreHyp, Spec.Rsa.privatePrecompute] at hpre
  split at hpre
  · rw [hw, Option.map_some, Option.some.injEq] at hpre
    show (if true = true then _ else _) = ws
    simp only [↓reduceIte]
    rw [wordsAt_take _ _ (pw_le_pre X), ← hpre, List.append_assoc, List.take_left' hl]
  · cases hpre

/-- `crtPtr`: our caller's `r31` into the frame, and `r31 :=` the primes'
values in `pre`, after `n`'s. -/
theorem crtPtr_ok {s t : State} (h : PreP true s) (A : AtCrt s t) :
    WP isa (.block crtPtr) t fun u =>
      (u.gpr .r31 = stackArg s 12 + BitVec.ofNat 64 (8 * Spec.Rsa.precomputedWords (s.gpr .r6).toNat) ∧
        u.mem = t.mem.writeW (fb s + BitVec.ofNat 64 oR31) (s.gpr .r31) ∧ u.sp = t.sp) ∧
      Keep [.r0, .r12, .r31] t u := by
  have hk := h.k2
  obtain a12 : (t.mem.writeW (fb s + BitVec.ofNat 64 oR31) (t.gpr .r31)).readW
      (fb s + BitVec.ofNat 64 (arg 12)) 64 = stackArg s 12 := by
    rw [Mem.readW_writeW_sep (Offset.sep _ (.inr (by unfold oR31 arg frameBytes; omega_arith))
      (by unfold arg frameBytes; omega_arith) (by unfold oR31; omega_arith)) (by decide), ← stackArgAddr_fb]
    exact A.mem.readW (in_aR14 (by decide)) (fun r hr => by rw [List.mem_singleton.mp hr]; exact h.ka.symm)
      (by decide)
  obtain i12 := arg_inP h A.rd (j := 12) (by decide)
  obtain iw : InRegions t.wr (fb s + BitVec.ofNat 64 oR31) 8 := by
    rw [A.wr]; exact in_fr s _ (by unfold oR31; omega_arith) (by unfold oR31 frameBytes; omega_arith)
  obtain c1 : oR31 < 2 ^ 15 := by decide
  obtain c2 : oR31 % 4 = 0 := by decide
  obtain c4 : arg 12 < 2 ^ 15 := by decide
  obtain c6 : arg 12 % 4 = 0 := by decide
  obtain e26 : t.gpr .r26 = BitVec.ofNat 64 (s.gpr .r6).toNat := A.r26.trans (gpr_ofNat _)
  obtain e31 : t.gpr .r31 = s.gpr .r31 := A.hi _ (by decide)
  obtain ev : (BitVec.ofNat 64 (s.gpr .r6).toNat + BitVec.ofNat 64 7) >>> 3 <<< 4 =
      BitVec.ofNat 64 (8 * Spec.Rsa.precomputedWords (s.gpr .r6).toNat) := by
    rw [Proof.Bignum.PPC64LE.Pre.ofNat_add7_shr3 _ (by omega_arith)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Spec.Rsa.precomputedWords,
      Spec.Rsa.modulusWords]
    rw [Nat.mod_eq_of_lt (a := ((s.gpr .r6).toNat + 7) / 8) (by omega_arith)]
    omega_arith
  refine VG.Proof.Bignum.PPC64LE.WP.keep _ ?_ (by decide)
  unfold crtPtr
  rw [← e31]
  prun [exec_addSp0, A.sp, e26, i12, a12, iw, c1, c2, c4, c6, ev]

/-- The words from the `n`th of `wordsAt`. -/
theorem wordsAt_off (m : Mem) (p : Addr) (n k : Nat) :
    Spec.Rsa.wordsAt m (p + BitVec.ofNat 64 (8 * n)) k = (Spec.Rsa.wordsAt m p (n + k)).drop n := by
  simp only [Spec.Rsa.wordsAt, List.range_add, List.map_append, List.map_map]
  rw [List.drop_left' (by simp)]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply]
  rw [Nat.mul_add, ← BitVec.ofNat_add_ofNat, BitVec.add_assoc]

/-- The words after `n`'s in `pre`, when `pre` holds the key's precomputed values. -/
theorem primes_of_hyp {s : State} (X : PreX s) {m : Mem}
    (hm : Spec.Rsa.wordsAt m (stackArg s 12) (stackArg s 13).toNat =
      Spec.Rsa.wordsAt s.mem (stackArg s 12) (stackArg s 13).toNat) :
    Spec.Rsa.wordsAt m (stackArg s 12 + BitVec.ofNat 64 (8 * Spec.Rsa.precomputedWords (s.gpr .r6).toNat))
        (Spec.Rsa.primeWords (stackArg s 1).toNat + Spec.Rsa.primeWords (stackArg s 3).toNat) =
      Spec.Rsa.primeR2 (Spec.Rsa.bytesAt s.mem (stackArg s 0) (stackArg s 1).toNat) ++
        Spec.Rsa.primeR2 (Spec.Rsa.bytesAt s.mem (stackArg s 2) (stackArg s 3).toNat) := by
  have hpre := X.hyp
  simp only [PreHyp, Spec.Rsa.privatePrecompute] at hpre
  split at hpre
  · cases hw : Spec.Rsa.publicPrecompute (Spec.Rsa.bytesAt s.mem (s.gpr .r5) (s.gpr .r6).toNat) with
    | none => rw [hw] at hpre; cases hpre
    | some ws =>
      rw [hw, Option.map_some, Option.some.injEq] at hpre
      obtain hl : ws.length = Spec.Rsa.precomputedWords (s.gpr .r6).toNat := by
        rw [publicPrecompute_length hw, Proof.Rsa.bytesAt_length']
      obtain hL : (stackArg s 13).toNat = Spec.Rsa.precomputedWords (s.gpr .r6).toNat +
          (Spec.Rsa.primeWords (stackArg s 1).toNat + Spec.Rsa.primeWords (stackArg s 3).toNat) := by
        rw [X.pl]; unfold Spec.Rsa.privatePrecomputedWords; omega_using []
      rw [wordsAt_off, ← hL, hm, ← hpre, List.append_assoc, ← hl, List.drop_left]
  · cases hpre

/-- The primes' values in `pre`, after `n`'s. -/
abbrev r2Rs (s : State) : Region :=
  ⟨stackArg s 12 + BitVec.ofNat 64 (8 * Spec.Rsa.precomputedWords (s.gpr .r6).toNat),
    8 * (Proof.Bignum.wsWords (stackArg s 1).toNat + Proof.Bignum.wsWords (stackArg s 3).toNat)⟩

theorem r2Rs_sub {s : State} (X : PreX s) : Region.Sub (r2Rs s) (preR s) := by
  refine Offset.sub_base _ ?_
  rw [X.pl]
  unfold Spec.Rsa.privatePrecomputedWords Spec.Rsa.primeWords Spec.Rsa.modulusWords Proof.Bignum.wsWords
  omega_using []

/-- `vg_rsa_private_crt_precomputed`'s precondition at the call, after
`crtPtr`. -/
theorem crt_preP {s t u : State} (h : PreP true s) (X : PreX s) (A : AtCrt s t) (k : Keep [.r0, .r12, .r31] t u)
    (hm : u.mem = t.mem.writeW (fb s + BitVec.ofNat 64 oR31) (s.gpr .r31)) (hsp : u.sp = t.sp)
    (h31 : u.gpr .r31 = stackArg s 12 + BitVec.ofNat 64 (8 * Spec.Rsa.precomputedWords (s.gpr .r6).toNat)) :
    Proof.Bignum.PPC64LE.Crt.fnContractP.pre (crtEntryG s u [r2Rs s]) := by
  have hk := h.k2
  obtain hpsa : ∀ i < 10, u.mem.readW (fb s + BitVec.ofNat 64 (96 + 8 * i)) 64 = stackArg s (2 + i) := fun i hi => by
    rw [hm, Mem.readW_writeW_sep (Offset.sep _ (.inl (by unfold oR31; omega_arith))
      (by omega_arith) (by unfold oR31; omega_arith)) (by decide)]
    exact A.psa i hi
  obtain kk : ∀ r ∈ [Reg.r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10], u.gpr r = t.gpr r := fun r hr =>
    k.gpr _ (by revert r; decide)
  obtain hc := crt_preG (X := [r2Rs s]) h A kk hpsa hsp
  obtain g : ∀ r, r ∉ linkRegs → r ∈ [Reg.r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10] →
      (crtEntryG s u [r2Rs s]).gpr r = t.gpr r := fun r h1 h2 => (State.callEntry_gpr u h1).trans (kk r h2)
  obtain e31 : (crtEntryG s u [r2Rs s]).gpr .r31 = stackArg s 12 +
      BitVec.ofNat 64 (8 * Spec.Rsa.precomputedWords (s.gpr .r6).toNat) :=
    (State.callEntry_gpr u (by decide)).trans h31
  obtain sa := fun i hi => crtEntryG_stackArg A hpsa hsp (X := [r2Rs s]) (i := i) hi
  obtain hr : Proof.Bignum.PPC64LE.Crt.r2R (crtEntryG s u [r2Rs s]) = r2Rs s := by
    simp only [Proof.Bignum.PPC64LE.Crt.r2R, e31, g .r10 (by decide) (by decide), A.r10, sa 1 (by decide)]
  obtain sub := r2Rs_sub X
  obtain mk : Region.Sub (mR s) (kR s) := frame_sub s (by unfold oM frameBytes; omega_arith)
  have wP := X.wP
  have hpl := X.pl
  refine ⟨hr ▸ hc, ?_, ?_, ?_, ?_⟩
  · rw [hr]
    simp only [g .r3 (by decide) (by decide), g .r4 (by decide) (by decide), A.r3, A.r4]
    exact (X.kP.sub_left mk).sub_right sub
  · rw [hr, sa 8 (by decide), sa 9 (by decide)]
    exact (X.sP.sub_right sub).symm
  · rw [hr, e31]
    rw [hpl] at wP
    unfold Spec.Rsa.privatePrecomputedWords Spec.Rsa.primeWords Spec.Rsa.modulusWords at wP
    simp only [Proof.Bignum.wsWords]
    rw [Offset.toNat_add_ofNat]
    all_goals omega_arith
  · have hfu : Frame [kR s] s.mem u.mem := by
      rw [hm]
      exact A.mem.writeW (List.mem_singleton_self _) _
        (frame_contains s (by unfold oR31 frameBytes; omega_arith))
    obtain hb := fun {p : Addr} {len : Nat} (hd : Region.Disjoint ⟨p, len⟩ (kR s)) (hl : len ≤ 2 ^ 64) =>
      bytes_of_frame (s := s) (rs := [kR s]) hfu (p := p) (len := len)
        (fun r hr => by rw [List.mem_singleton.mp hr]; exact hd) hl
    obtain hw : Spec.Rsa.wordsAt u.mem (stackArg s 12) (stackArg s 13).toNat =
        Spec.Rsa.wordsAt s.mem (stackArg s 12) (stackArg s 13).toNat :=
      words_of_frame hfu (fun r hr => by
        rw [List.mem_singleton.mp hr, Nat.mul_comm]; exact X.kP.symm) (by have := X.wP; omega_arith)
    simp only [State.withRegions_mem, State.callEntry_mem, e31, g .r9 (by decide) (by decide),
      g .r10 (by decide) (by decide), A.r9, A.r10, sa 0 (by decide), sa 1 (by decide), Nat.reduceAdd]
    rw [hb h.kp.symm (by have := h.wp; omega_arith), hb h.kq.symm (by have := h.wq; omega_arith)]
    exact primes_of_hyp X hw

theorem crtP_noFrames : Impl.Bignum.PPC64LE.Crt.crtP.noFrames = true := by decide +kernel

/-- The slot of our caller's `r31` is apart from what the call writes. -/
theorem r31_apart {s : State} (h : PreP true s) {r : Region} (hr : r ∈ crtWr s) :
    Region.Disjoint ⟨fb s + BitVec.ofNat 64 oR31, 8⟩ r := by
  have hk := h.k2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Offset.disjoint _ (.inr (by unfold oM oR31; omega_arith)) (by unfold oR31; omega_arith)
      (by unfold oM; omega_arith)
  · exact h.ks.sub_left (frame_sub s (by unfold oR31 frameBytes; omega_arith))

/-- The regions of the call of `vg_rsa_private_crt_precomputed`. -/
theorem coversP {s t u : State} (h : PreP true s) (X : PreX s) (A : AtCrt s t) (k : Keep [.r0, .r12, .r31] t u) :
    Covers (crtRd s ++ [r2Rs s] ++ crtWr s) (u.rd ++ u.wr) ∧ Covers (crtWr s) u.wr := by
  obtain ⟨hc0, hw0⟩ := crt_covers h A
  refine ⟨?_, by rw [k.wr]; exact hw0⟩
  rw [k.rd, k.wr]
  refine Covers.append_left (Covers.append_left (fun a n ⟨r, hr, c⟩ => hc0 a n ⟨r, List.mem_append_left _ hr, c⟩)
    (Covers.left (Covers.of_sub fun r hr => ?_))) (Covers.right hw0)
  rw [List.mem_singleton.mp hr]
  refine ⟨preR s, by rw [A.rd, h.hrd]; simp [rdL], 8 * Spec.Rsa.precomputedWords (s.gpr .r6).toNat, rfl, ?_⟩
  have := X.pl
  unfold Spec.Rsa.privatePrecomputedWords Spec.Rsa.primeWords Spec.Rsa.modulusWords at this
  simp only [Proof.Bignum.wsWords]
  omega_using [this]

/-- After `vg_rsa_private_crt_precomputed`, called from the state `u` after
`crtPtr`, from the state `t` at the call of the CRT. -/
def AfterP (s v : State) : Prop :=
  ∃ t u, AtCrt s t ∧ Keep [.r0, .r12, .r31] t u ∧ u.mem = t.mem.writeW (fb s + BitVec.ofNat 64 oR31) (s.gpr .r31) ∧
    u.sp = t.sp ∧ v.rd = u.rd ∧ v.wr = u.wr ∧ v.sp = u.sp ∧ Frame (crtWr s) u.mem v.mem ∧
    (∀ r ∈ preserved, v.gpr r = u.gpr r) ∧
    Proof.Bignum.PPC64LE.Crt.fnContractP.post (crtEntryG s u [r2Rs s])
      (v.withRegions (crtRd s ++ [r2Rs s]) (crtWr s))

theorem callP_ok {s t u : State} (h : PreP true s) (X : PreX s) (A : AtCrt s t) (k : Keep [.r0, .r12, .r31] t u)
    (hm : u.mem = t.mem.writeW (fb s + BitVec.ofNat 64 oR31) (s.gpr .r31)) (hsp : u.sp = t.sp)
    (h31 : u.gpr .r31 = stackArg s 12 + BitVec.ofNat 64 (8 * Spec.Rsa.precomputedWords (s.gpr .r6).toNat)) :
    WP isa crtCallP u (AfterP s) := by
  obtain ⟨hc, hw⟩ := coversP h X A k
  unfold crtCallP
  exact WP.call (k := Proof.Bignum.PPC64LE.Crt.fnContractP) Proof.Bignum.PPC64LE.Crt.fn_correctP
    (crt_preP h X A k hm hsp h31) hc hw (fun v hrd hwr hsp' hf hpres _ hpost =>
      ⟨t, u, A, k, hm, hsp, hrd, hwr, hsp', hf, hpres, hpost⟩) crtP_noFrames

/-- Our caller's `r31` back, after `vg_rsa_private_crt_precomputed`: what
`vg_rsa_private_crt` gives. -/
theorem restoreP_ok {s v : State} (h : PreP true s) (hv : AfterP s v) :
    WP isa (.block crtRestore) v fun w => Mid s w ∧ crtOut s w := by
  obtain ⟨t, u, A, k, hm, hsp, hrd, hwr, hsp', hf, hp, hpost⟩ := hv
  have hk := h.k2
  obtain mk : Region.Sub (mR s) (kR s) := frame_sub s (by unfold oM frameBytes; omega_arith)
  obtain hfu : Frame [kR s] s.mem u.mem := by
    rw [hm]
    exact A.mem.writeW (List.mem_singleton_self _) _ (frame_contains s (by unfold oR31 frameBytes; omega_arith))
  obtain r31v : v.mem.readW (fb s + BitVec.ofNat 64 oR31) 64 = s.gpr .r31 := by
    rw [hf.readW (Region.contains_self _ _) (fun r hr => r31_apart h hr) (by decide), hm, Mem.readW_writeW_self64]
  obtain i31 : InRegions (v.rd ++ v.wr) (fb s + BitVec.ofNat 64 oR31) 8 := by
    rw [hrd, hwr, k.rd, k.wr, A.wr]
    exact in_fr' s _ _ (by unfold oR31; omega_arith) (by unfold oR31 frameBytes; omega_arith)
  obtain vsp : v.sp = fb s := hsp'.trans (hsp.trans A.sp)
  obtain c1 : oR31 < 2 ^ 15 := by decide
  obtain c2 : oR31 % 4 = 0 := by decide
  refine WP.mono (VG.Proof.Bignum.PPC64LE.WP.keep [.r12, .r31] (Q := fun w => w.gpr .r31 = s.gpr .r31 ∧
    w.mem = v.mem ∧ w.sp = v.sp) (by unfold crtRestore; prun [exec_addSp0, vsp, i31, r31v, c1, c2]) rfl)
    fun w ⟨⟨w31, wm, wsp⟩, kw⟩ => ⟨?_, ?_⟩
  · have g : ∀ r, r ∉ [Reg.r12, .r31] → r ∉ [Reg.r0, .r12, .r31] → r ∈ preserved → w.gpr r = t.gpr r :=
      fun r h1 h1' h2 => by rw [kw.gpr _ h1, hp r h2, k.gpr _ h1']
    refine ⟨wsp.trans vsp, by rw [kw.rd, hrd, k.rd, A.rd], by rw [kw.wr, hwr, k.wr, A.wr],
      (g _ (by decide) (by decide) (by decide)).trans A.r24, (g _ (by decide) (by decide) (by decide)).trans A.r25,
      (g _ (by decide) (by decide) (by decide)).trans A.r26, (g _ (by decide) (by decide) (by decide)).trans A.r27,
      (g _ (by decide) (by decide) (by decide)).trans A.r28, (g _ (by decide) (by decide) (by decide)).trans A.r29,
      fun r hr => ?_, ?_, ?_, ?_⟩
    · by_cases e : r = .r31
      · subst e; exact w31
      · exact (g r (by revert e; revert hr; revert r; decide) (by revert e; revert hr; revert r; decide)
          (by clear e; revert hr; revert r; decide)).trans (A.hi r hr)
    · rw [wm]
      refine (hfu.mono fun r hr => ?_).trans (hf.sub fun r hr => ?_)
      · rw [List.mem_singleton.mp hr]; exact List.mem_cons_self ..
      · simp only [crtWr, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ⟨_, List.mem_cons_self .., mk⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), fun _ h => h⟩
    · rw [wm]
      refine (A.sv.frame (rs := [⟨fb s + BitVec.ofNat 64 oR31, 8⟩]) (by
          rw [hm]; exact Frame.writeW (Frame.refl _ t.mem) (List.mem_singleton_self _) _ (Region.contains_self _ _))
        fun p hp' r hr => ?_).frame hf fun p hp' r hr => below_apart h (by
          have := saved_offs p hp'; unfold oSave oM at *; omega_arith) hr
      rw [List.mem_singleton.mp hr]
      have := saved_offs p hp'
      exact Offset.disjoint _ (.inl (by unfold oSave oR31 at *; omega_arith)) (by unfold oSave at *; omega_arith)
        (by unfold oR31; omega_arith)
    · rw [wm, hf.readW (Region.contains_self _ _) (fun r hr => below_apart h (by decide) hr) (by decide), hm,
        Mem.readW_writeW_sep (Offset.sep _ (.inl (by decide)) (by decide) (by decide)) (by decide)]
      exact A.ls
  · have g : ∀ r, r ∉ linkRegs → r ∈ [Reg.r3, .r5, .r6, .r7, .r9, .r10] →
        (crtEntryG s u [r2Rs s]).gpr r = t.gpr r := fun r h1 h2 =>
      (State.callEntry_gpr u h1).trans (k.gpr _ (by clear h1; revert h2; revert r; decide))
    obtain hpsa : ∀ i < 10, u.mem.readW (fb s + BitVec.ofNat 64 (96 + 8 * i)) 64 = stackArg s (2 + i) := fun i hi => by
      rw [hm, Mem.readW_writeW_sep (Offset.sep _ (.inl (by unfold oR31; omega_arith))
        (by omega_arith) (by unfold oR31; omega_arith)) (by decide)]
      exact A.psa i hi
    obtain sa := fun i hi => crtEntryG_stackArg A hpsa hsp (X := [r2Rs s]) (i := i) hi
    simp only [Proof.Bignum.PPC64LE.Crt.fnContractP, Proof.Bignum.PPC64LE.Crt.postCore,
      g .r3 (by decide) (by decide), g .r5 (by decide) (by decide), g .r6 (by decide) (by decide),
      g .r7 (by decide) (by decide), g .r9 (by decide) (by decide), g .r10 (by decide) (by decide),
      A.r3, A.r5, A.r6, A.r7, A.r9, A.r10,
      sa 0 (by decide), sa 1 (by decide), sa 2 (by decide), sa 4 (by decide), sa 6 (by decide),
      State.withRegions_mem, State.withRegions_gpr, State.callEntry_mem, Nat.reduceAdd] at hpost
    obtain ei : (⟨s.gpr .r9, (s.gpr .r6).toNat⟩ : Region) = iR s := by simp only [iR, h.h10]
    obtain hb := fun {p : Addr} {len : Nat} (hd : Region.Disjoint ⟨p, len⟩ (kR s)) (hl : len ≤ 2 ^ 64) =>
      bytes_of_frame (s := s) (rs := [kR s]) hfu (p := p) (len := len)
        (fun r hr => by rw [List.mem_singleton.mp hr]; exact hd) hl
    rw [hb h.kn.symm (by have := h.wn; omega_arith), hb (ei ▸ h.ki.symm) (by have := h.k2; omega_arith),
      hb h.kp.symm (by have := h.wp; omega_arith), hb h.kq.symm (by have := h.wq; omega_arith),
      hb (h.h5 ▸ h.kdp.symm) (by have := h.wdp; omega_arith), hb (h.h7 ▸ h.kdq.symm) (by have := h.wdq; omega_arith),
      hb (h.h9 ▸ h.kqi.symm) (by have := h.wqi; omega_arith)] at hpost
    show Spec.Rsa.written w.mem _ _ ((w.gpr .r3).setWidth 32) _
    rw [wm, kw.gpr .r3 (by decide)]
    exact hpost

/-- With the key's precomputed values: `vg_rsa_private_crt_precomputed`, given
the primes' values in `r31`, our caller's `r31` kept in the frame. -/
theorem crt_true (s : State) (h : PreP true s) (X : PreX s) : CrtOk true s := fun t Q A hQ => by
  unfold crtStep
  refine WP.seq (WP.mono (crtPtr_ok h A) fun u ⟨⟨h31, hm, hsp⟩, k⟩ => ?_)
  exact WP.seq (WP.mono (callP_ok h X A k hm hsp h31) fun v hv =>
    WP.mono (restoreP_ok h hv) fun w ⟨M, C⟩ => hQ w M C)

theorem codeP_correct (s : State) (hpre : (Proof.Rsa.privateCheckedPrecomputedContract abi frameBytes).pre s) :
    ∃ tr t, Exec isa codeP s tr t ∧ abiPreserved s t ∧ fnPost s t := by
  obtain ⟨h, X⟩ := preP_ofP hpre
  exact WP.mono (codeG_correct s h (crt_true s h X) (step_true s h X)) fun t ⟨ha, hf⟩ =>
    ⟨ha, hf (preValOk_of X X.hyp)⟩

end VG.Proof.Rsa.PPC64LE.Priv

end

/-!
# `vg_rsa_private_checked` on PPC64LE: constant time

Two runs are related by `Two` (`MontCT.lean`) at each step, both satisfying
the same predicate for the same public data (`dataOf`): the blocks between
the calls by the taint analysis (`PrivTaint.lean`), and the calls by the
callees' constant time (`RelCT.callEx`), whose public data at the call the
correctness facts fix (`crt_pub`, `pre_pub`, `pub_pub`); what each run
satisfies after each step follows from correctness (`two_post`).
-/

@[expose] public section

namespace VG.Proof.Rsa.PPC64LE.Priv

open VG VG.PPC64LE VG.Impl.Rsa.PPC64LE.Priv
open VG.Proof.Bignum.PPC64LE (Two Pins two_post)

/-- The public data. -/
def dataOf (s : State) : List (BitVec 64) × List (BitVec 64) × List Nat × Addr :=
  (argRegs.map s.gpr, (List.range 12).map (stackArg s),
    (Spec.Rsa.bytesAt s.mem (s.gpr .r5) (s.gpr .r6).toNat ++ Spec.Rsa.bytesAt s.mem (s.gpr .r7) (s.gpr .r8).toNat).map
      (·.toNat), s.sp)

theorem pub_data {s₁ s₂ : State} (h : (Proof.Rsa.privateCheckedContract abi frameBytes).pub s₁ s₂) :
    dataOf s₁ = dataOf s₂ := by
  have e : frameBytes = 3327 + 1 := rfl
  rw [e] at h
  sig_pub [Proof.Rsa.privateCheckedContract, Proof.Rsa.privateCheckedSig, abi, argRegs, stackArgs_twelve,
    List.append_eq] at h
  simp only [List.getD_cons_succ, List.getD_cons_zero] at h
  obtain ⟨hsp, hl, h3, h4, h5, h6, h7, h8, h9, h10, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := h
  unfold dataOf
  rw [hl]
  simp only [argRegs, List.map_cons, List.map_nil, stackArgs_twelve, h3, h4, h5, h6, h7, h8, h9, h10, a0,
    a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, hsp]

/-- The public data's facts, of `vg_rsa_private_checked` or, with `pc`, of
`vg_rsa_private_checked_precomputed`. -/
structure Same (pc : Bool) (s₁ s₂ : State) : Prop where
  gpr : ∀ r ∈ argRegs, s₁.gpr r = s₂.gpr r
  arg : ∀ i < 12, stackArg s₁ i = stackArg s₂ i
  sp : s₁.sp = s₂.sp
  n : Spec.Rsa.bytesAt s₁.mem (s₁.gpr .r5) (s₁.gpr .r6).toNat = Spec.Rsa.bytesAt s₂.mem (s₂.gpr .r5) (s₂.gpr .r6).toNat
  e : Spec.Rsa.bytesAt s₁.mem (s₁.gpr .r7) (s₁.gpr .r8).toNat = Spec.Rsa.bytesAt s₂.mem (s₂.gpr .r7) (s₂.gpr .r8).toNat
  arg12 : pc = true → stackArg s₁ 12 = stackArg s₂ 12
  pv : preVal pc s₁ = preVal pc s₂

theorem same_of {s₁ s₂ : State} (h : dataOf s₁ = dataOf s₂) : Same false s₁ s₂ := by
  simp only [dataOf, Prod.mk.injEq] at h
  obtain ⟨hr, ha, hb, hsp⟩ := h
  have gr : ∀ r ∈ argRegs, s₁.gpr r = s₂.gpr r := List.map_inj_left.mp hr
  have h6 : s₁.gpr .r6 = s₂.gpr .r6 := gr _ (by decide)
  have h8 : s₁.gpr .r8 = s₂.gpr .r8 := gr _ (by decide)
  rw [List.map_append, List.map_append] at hb
  obtain ⟨hn, he⟩ := List.append_inj hb (by simp [Proof.Rsa.bytesAt_length', h6])
  have hn' := (List.map_inj_right (fun _ _ h => BitVec.toNat_inj.1 h)).1 hn
  exact ⟨gr, fun i hi => List.map_inj_left.mp ha i (List.mem_range.mpr hi), hsp, hn',
    (List.map_inj_right (fun _ _ h => BitVec.toNat_inj.1 h)).1 he, (fun h => nomatch h),
    by simp only [preVal, Bool.false_eq_true, ↓reduceIte]; rw [hn', h6]⟩

/-- On entry, with the public data `d`. -/
def Φ0 (d : List (BitVec 64) × List (BitVec 64) × List Nat × Addr) (s : State) : Prop :=
  (Proof.Rsa.privateCheckedContract abi frameBytes).pre s ∧ dataOf s = d

/-- Two states for the same public data. -/
theorem same {d} {s₁ s₂ : State} (h₁ : Φ0 d s₁) (h₂ : Φ0 d s₂) : Same false s₁ s₂ := same_of (h₁.2.trans h₂.2.symm)

theorem fb_same {pc : Bool} {s₁ s₂ : State} (S : Same pc s₁ s₂) : fb s₁ = fb s₂ := by simp only [fb, S.sp]

theorem r_same {pc : Bool} {s₁ s₂ : State} (S : Same pc s₁ s₂) {r : Reg} (hr : r ∈ argRegs := by decide) :
    s₁.gpr r = s₂.gpr r := S.gpr r hr

/-- The public data, from its facts. -/
theorem pub_of {s₁ s₂ : State} (hsp : s₁.sp = s₂.sp) (hr : ∀ r ∈ argRegs, s₁.gpr r = s₂.gpr r)
    (ha : ∀ i < 12, stackArg s₁ i = stackArg s₂ i)
    (hn : Spec.Rsa.bytesAt s₁.mem (s₁.gpr .r5) (s₁.gpr .r6).toNat = Spec.Rsa.bytesAt s₂.mem (s₂.gpr .r5) (s₂.gpr .r6).toNat)
    (he : Spec.Rsa.bytesAt s₁.mem (s₁.gpr .r7) (s₁.gpr .r8).toNat = Spec.Rsa.bytesAt s₂.mem (s₂.gpr .r7) (s₂.gpr .r8).toNat) :
    (Proof.Rsa.privateCheckedContract abi frameBytes).pub s₁ s₂ := by
  have e : frameBytes = 3327 + 1 := rfl
  rw [e]
  sig_pub [Proof.Rsa.privateCheckedContract, Proof.Rsa.privateCheckedSig, abi, argRegs, stackArgs_twelve,
    List.append_eq]
  simp only [List.getD_cons_succ, List.getD_cons_zero]
  exact ⟨hsp, by rw [hn, he], hr .r3 (by decide), hr .r4 (by decide), hr .r5 (by decide), hr .r6 (by decide),
    hr .r7 (by decide), hr .r8 (by decide), hr .r9 (by decide), hr .r10 (by decide), ha 0 (by decide),
    ha 1 (by decide), ha 2 (by decide), ha 3 (by decide), ha 4 (by decide), ha 5 (by decide), ha 6 (by decide),
    ha 7 (by decide), ha 8 (by decide), ha 9 (by decide), ha 10 (by decide), ha 11 (by decide)⟩

/-! ## The calls -/

theorem crt_pub {pc : Bool} {s₁ s₂ t₁ t₂ : State} (h₁ : PreP pc s₁) (h₂ : PreP pc s₂) (S : Same pc s₁ s₂) (A₁ : AtCrt s₁ t₁)
    (A₂ : AtCrt s₂ t₂) : Proof.Bignum.PPC64LE.Crt.fnContract.pub (crtEntry s₁ t₁) (crtEntry s₂ t₂) := by
  have g : ∀ {s t : State}, ∀ r, r ∉ linkRegs → (crtEntry s t).gpr r = t.gpr r :=
    fun r hr => State.callEntry_gpr _ hr
  have hn : ∀ {s t : State}, PreP pc s → AtCrt s t →
      Spec.Rsa.bytesAt t.mem (s.gpr .r5) (s.gpr .r6).toNat = Spec.Rsa.bytesAt s.mem (s.gpr .r5) (s.gpr .r6).toNat :=
    fun h A => bytes_of_frame A.mem (fun r hr => by rw [List.mem_singleton.mp hr]; exact h.kn.symm)
      (by have := h.wn; omega_using [])
  have hl : ∀ {s t : State}, AtCrt s t →
      (List.range 10).map (stackArg (crtEntry s t)) = (List.range 10).map fun i => stackArg s (2 + i) :=
    fun A => List.map_congr_left fun i hi => crtEntry_stackArg A (List.mem_range.mp hi)
  refine ⟨fun r hr => ?_, by rw [show (crtEntry s₁ t₁).sp = fb s₁ from A₁.sp,
      show (crtEntry s₂ t₂).sp = fb s₂ from A₂.sp, fb_same S], ?_, ?_⟩
  · rw [g r (fun h => by revert r; decide), g r (fun h => by revert r; decide)]
    simp only [argRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [A₁.r3, A₂.r3, fb_same S]
    · rw [A₁.r4, A₂.r4, r_same S]
    · rw [A₁.r5, A₂.r5, r_same S]
    · rw [A₁.r6, A₂.r6, r_same S]
    · rw [A₁.r7, A₂.r7, r_same S]
    · rw [A₁.r8, A₂.r8, r_same S]
    · rw [A₁.r9, A₂.r9, S.arg 0 (by decide)]
    · rw [A₁.r10, A₂.r10, S.arg 1 (by decide)]
  · rw [hl A₁, hl A₂]
    exact List.map_congr_left fun i hi => S.arg _ (by have := List.mem_range.mp hi; omega_using [this])
  · show Spec.Rsa.bytesAt t₁.mem ((crtEntry s₁ t₁).gpr .r5) ((crtEntry s₁ t₁).gpr .r6).toNat =
      Spec.Rsa.bytesAt t₂.mem ((crtEntry s₂ t₂).gpr .r5) ((crtEntry s₂ t₂).gpr .r6).toNat
    rw [g .r5 (by decide), g .r6 (by decide), g .r5 (by decide), g .r6 (by decide), A₁.r5, A₁.r6, A₂.r5,
      A₂.r6, hn h₁ A₁, hn h₂ A₂, S.n]

theorem pre_pub {s₁ s₂ t₁ t₂ : State} (h₁ : PreP false s₁) (h₂ : PreP false s₂) (S : Same false s₁ s₂) (A₁ : AtPre s₁ t₁)
    (A₂ : AtPre s₂ t₂) : Proof.Bignum.PPC64LE.Pre.fnContract.pub (t₁.callEntry.withRegions [nR s₁] (preWr s₁))
      (t₂.callEntry.withRegions [nR s₂] (preWr s₂)) := by
  have g : ∀ {s t : State}, ∀ r, r ∉ linkRegs → (t.callEntry.withRegions [nR s] (preWr s)).gpr r = t.gpr r :=
    fun r hr => State.callEntry_gpr _ hr
  have hn : ∀ {s t : State}, PreP false s → AtPre s t →
      Spec.Rsa.bytesAt t.mem (s.gpr .r5) (s.gpr .r6).toNat = Spec.Rsa.bytesAt s.mem (s.gpr .r5) (s.gpr .r6).toNat :=
    fun h A => bytes_of_frame A.mem (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact h.kn.symm
      · exact h.ns) (by have := h.wn; omega_using [])
  simp only [Proof.Bignum.PPC64LE.Pre.fnContract, g .r3 (by decide), g .r4 (by decide), g .r5 (by decide),
    g .r6 (by decide), g .r7 (by decide), g .r8 (by decide), A₁.r3, A₁.r4, A₁.r5, A₁.r6, A₁.r7, A₁.r8, A₂.r3,
    A₂.r4, A₂.r5, A₂.r6, A₂.r7, A₂.r8, State.withRegions_mem, State.callEntry_mem, State.withRegions_sp,
    State.callEntry_sp, A₁.sp, A₂.sp]
  rw [hn h₁ A₁, hn h₂ A₂, S.n, fb_same S, r_same S (r := .r5), r_same S (r := .r6), S.arg 10 (by decide),
    S.arg 11 (by decide)]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem pub_pub {pc : Bool} {s₁ s₂ t₁ t₂ : State} (h₁ : PreP pc s₁) (h₂ : PreP pc s₂) (S : Same pc s₁ s₂)
    (A₁ : AtPubC pc s₁ t₁) (A₂ : AtPubC pc s₂ t₂) : Proof.Bignum.PPC64LE.Pub.fnContract.pub (pubEntry s₁ t₁) (pubEntry s₂ t₂) := by
  have g : ∀ {s t : State}, ∀ r, r ∉ linkRegs → (pubEntry s t).gpr r = t.gpr r :=
    fun r hr => State.callEntry_gpr _ hr
  have he : ∀ {s t : State}, PreP pc s → AtPubC pc s t →
      Spec.Rsa.bytesAt t.mem (s.gpr .r7) (s.gpr .r8).toNat = Spec.Rsa.bytesAt s.mem (s.gpr .r7) (s.gpr .r8).toNat :=
    fun h A => bytes_of_frame A.mem (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact h.ke.symm
      · exact h.es) (by have := h.we; omega_using [])
  obtain ⟨a₁, b₁⟩ := pubEntry_sa A₁
  obtain ⟨a₂, b₂⟩ := pubEntry_sa A₂
  simp only [Proof.Bignum.PPC64LE.Pub.fnContract, g .r3 (by decide), g .r4 (by decide), g .r5 (by decide),
    g .r6 (by decide), g .r7 (by decide), g .r8 (by decide), g .r9 (by decide), g .r10 (by decide), A₁.r3, A₁.r4,
    A₁.r5, A₁.r6, A₁.r7, A₁.r8, A₁.r9, A₁.r10, A₂.r3, A₂.r4, A₂.r5, A₂.r6, A₂.r7, A₂.r8, A₂.r9, A₂.r10, a₁, b₁, a₂,
    b₂, State.withRegions_mem, State.callEntry_mem, State.withRegions_sp, State.callEntry_sp, A₁.sp, A₂.sp,
    pre_toNat h₁, pre_toNat h₂]
  rw [A₁.pre, A₂.pre, he h₁ A₁, he h₂ A₂, S.pv, S.e, fb_same S, r_same S (r := .r3), r_same S (r := .r6),
    r_same S (r := .r7), r_same S (r := .r8), S.arg 10 (by decide), S.arg 11 (by decide)]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The chain -/

/-- The public data. -/
abbrev Data := List (BitVec 64) × List (BitVec 64) × List Nat × Addr

/-- What the chain needs of the entry states `E d s` for the public data `d`. -/
structure EntryOk {D : Type} (pc : Bool) (E : D → State → Prop) : Prop where
  pre : ∀ d s, E d s → PreP pc s
  same : ∀ d s₁ s₂, E d s₁ → E d s₂ → Same pc s₁ s₂

section

variable {D : Type} (E : D → State → Prop)

def Φ1 (d : D) (u : State) : Prop := ∃ s, E d s ∧ u = allocated frameBytes s
def Ψ1 (d : D) (u : State) : Prop := ∃ s, E d s ∧ AtCrt s u
def Ψ2 (d : D) (u : State) : Prop := ∃ s, E d s ∧ Mid s u ∧ crtOut s u
def Ψ3 (d : D) (u : State) : Prop := ∃ s, E d s ∧ AtPre s u
def ΨC (d : D) (u : State) : Prop := ∃ s, E d s ∧ AtCopy s u
def Ψ4 (pc : Bool) (d : D) (u : State) : Prop := ∃ s, E d s ∧ AtPub pc s u
def Ψ5 (pc : Bool) (d : D) (u : State) : Prop := ∃ s, E d s ∧ AtPubC pc s u
def Ψ6 (pc : Bool) (d : D) (u : State) : Prop := ∃ s, E d s ∧ AtCmp pc s u

variable {E} {pc : Bool}

theorem crt_rel (hE : EntryOk pc E) : RelCT isa (Two (Ψ1 E)) crtCall fun _ _ => True := by
  unfold crtCall
  refine RelCT.callEx Proof.Bignum.PPC64LE.Crt.fn_correct Proof.Bignum.PPC64LE.Crt.fn_ct
    fun u₁ u₂ ⟨_, ⟨s₁, φ₁, A₁⟩, ⟨s₂, φ₂, A₂⟩, _⟩ => ?_
  have h₁ := hE.pre _ _ φ₁
  have h₂ := hE.pre _ _ φ₂
  exact ⟨crtRd s₁, crtWr s₁, crtRd s₂, crtWr s₂, crt_pre h₁ A₁, crt_pre h₂ A₂,
    crt_pub h₁ h₂ (hE.same _ _ _ φ₁ φ₂) A₁ A₂, (crt_covers h₁ A₁).1, (crt_covers h₁ A₁).2, (crt_covers h₂ A₂).1,
    (crt_covers h₂ A₂).2⟩

theorem pre_rel (hE : EntryOk false E) : RelCT isa (Two (Ψ3 E)) preCall fun _ _ => True := by
  unfold preCall
  refine RelCT.callEx Proof.Bignum.PPC64LE.Pre.fn_correct Proof.Bignum.PPC64LE.Pre.fn_ct
    fun u₁ u₂ ⟨_, ⟨s₁, φ₁, A₁⟩, ⟨s₂, φ₂, A₂⟩, _⟩ => ?_
  have h₁ := hE.pre _ _ φ₁
  have h₂ := hE.pre _ _ φ₂
  exact ⟨[nR s₁], preWr s₁, [nR s₂], preWr s₂, pre_pre h₁ A₁, pre_pre h₂ A₂,
    pre_pub h₁ h₂ (hE.same _ _ _ φ₁ φ₂) A₁ A₂, (pre_covers h₁ A₁).1, (pre_covers h₁ A₁).2, (pre_covers h₂ A₂).1,
    (pre_covers h₂ A₂).2⟩

theorem pub_rel (hE : EntryOk pc E) : RelCT isa (Two (Ψ5 E pc)) pubCall fun _ _ => True := by
  unfold pubCall
  refine RelCT.callEx Proof.Bignum.PPC64LE.Pub.fn_correct Proof.Bignum.PPC64LE.Pub.fn_ct
    fun u₁ u₂ ⟨_, ⟨s₁, φ₁, A₁⟩, ⟨s₂, φ₂, A₂⟩, _⟩ => ?_
  have h₁ := hE.pre _ _ φ₁
  have h₂ := hE.pre _ _ φ₂
  obtain ⟨p₁, c₁, w₁⟩ := pub_pre h₁ A₁
  obtain ⟨p₂, c₂, w₂⟩ := pub_pre h₂ A₂
  exact ⟨pubRd s₁, pubWr s₁, pubRd s₂, pubWr s₂, p₁, p₂, pub_pub h₁ h₂ (hE.same _ _ _ φ₁ φ₂) A₁ A₂, c₁, w₁, c₂,
    w₂⟩

theorem pins_Ψ6 (hE : EntryOk pc E) : Pins (Ψ6 E pc) [.r24, .r26, .r29] := by
  rintro d u₁ u₂ ⟨s₁, φ₁, A₁⟩ ⟨s₂, φ₂, A₂⟩ r hr
  have S := hE.same _ _ _ φ₁ φ₂
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · rw [A₁.r24, A₂.r24, r_same S]
  · rw [A₁.r26, A₂.r26, r_same S]
  · rw [A₁.r29, A₂.r29, r_same S]

theorem pins_ΨC (hE : EntryOk true E) : Pins (ΨC E) [.r3, .r4, .r5] := by
  rintro d u₁ u₂ ⟨s₁, φ₁, A₁⟩ ⟨s₂, φ₂, A₂⟩ r hr
  have S := hE.same _ _ _ φ₁ φ₂
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · rw [A₁.r3, A₂.r3, S.arg12 rfl]
  · rw [A₁.r4, A₂.r4, fb_same S]
  · rw [A₁.r5, A₂.r5, r_same S]

/-- `n`'s values computed. -/
theorem step_rel_false (hE : EntryOk false E) : RelCT isa (Two (Ψ2 E)) (preStep false) (Two (Ψ4 E false)) :=
  RelCT.seq (two_post (Ψ := Ψ3 E) (preArgs_taint (Ψ2 E)) fun _ _ ⟨s, φ, M, C⟩ =>
    WP.mono (preArgs_ok (hE.pre _ _ φ) M C) fun _ A => ⟨s, φ, A⟩)
    (two_post (pre_rel hE) fun _ _ ⟨s, φ, A⟩ => preCall_ok (hE.pre _ _ φ) A fun _ B => ⟨s, φ, B⟩)

/-- `n`'s values copied from `pre`. -/
theorem step_rel_true (hE : EntryOk true E) (hX : ∀ d s, E d s → PreX s) :
    RelCT isa (Two (Ψ2 E)) (preStep true) (Two (Ψ4 E true)) :=
  RelCT.seq (two_post (Ψ := ΨC E) (preArgsP_taint (Ψ2 E)) fun _ _ ⟨s, φ, M, C⟩ =>
    WP.mono (preArgsP_ok (hE.pre _ _ φ) M C) fun _ A => ⟨s, φ, A⟩)
    (two_post (preCopy_taint (pins_ΨC hE)) fun _ _ ⟨s, φ, A⟩ =>
      WP.mono (preCopy_ok (hE.pre _ _ φ) (hX _ _ φ) A) fun _ B => ⟨s, φ, B⟩)

/-- `vg_rsa_private_crt`. -/
theorem crt_step_rel_false (hE : EntryOk false E) : RelCT isa (Two (Ψ1 E)) (crtStep false) (Two (Ψ2 E)) :=
  two_post (crt_rel hE) fun _ _ ⟨s, φ, A⟩ => crtCall_ok (hE.pre _ _ φ) A fun _ M C => ⟨s, φ, M, C⟩

theorem body_rel (hE : EntryOk pc E) (hcrt : RelCT isa (Two (Ψ1 E)) (crtStep pc) (Two (Ψ2 E)))
    (hstep : RelCT isa (Two (Ψ2 E)) (preStep pc) (Two (Ψ4 E pc))) :
    RelCT isa (Two (Φ1 E)) (bodyG pc) fun _ _ => True := by
  unfold bodyG
  refine RelCT.seq (two_post (Ψ := Ψ1 E) (setup_taint (Φ1 E)) fun d u ⟨s, φ, e⟩ =>
    e ▸ WP.mono (setup_ok (hE.pre _ _ φ)) fun v A => ⟨s, φ, A⟩) ?_
  refine RelCT.seq hcrt ?_
  refine RelCT.seq hstep ?_
  refine RelCT.seq (two_post (Ψ := Ψ5 E pc) (pubArgs_taint (Ψ4 E pc)) fun d u ⟨s, φ, A⟩ =>
    WP.mono (pubArgs_ok (hE.pre _ _ φ) A) fun v B => ⟨s, φ, B⟩) ?_
  refine RelCT.seq (two_post (Ψ := Ψ6 E pc) (pub_rel hE) fun d u ⟨s, φ, A⟩ =>
    pubCall_ok (hE.pre _ _ φ) A fun v B => ⟨s, φ, B⟩) ?_
  exact tail_taint (pins_Ψ6 hE)

theorem codeG_rel (hE : EntryOk pc E) (hcrt : RelCT isa (Two (Ψ1 E)) (crtStep pc) (Two (Ψ2 E)))
    (hstep : RelCT isa (Two (Ψ2 E)) (preStep pc) (Two (Ψ4 E pc))) :
    RelCT isa (Two E) (.frame (.alloc frameBytes) (bodyG pc) (.free frameBytes)) fun _ _ => True :=
  RelCT.alloc (fun _ _ ⟨_, _, _, hsp⟩ => hsp) ((body_rel hE hcrt hstep).mono
    (fun a b ⟨s, t, ⟨d, φs, φt, hsp⟩, ea, eb⟩ =>
      ⟨d, ⟨s, φs, ea⟩, ⟨t, φt, eb⟩, by rw [ea, eb]; simp only [allocated, hsp]⟩) fun _ _ h => h)

end

theorem entry_ok : EntryOk false Φ0 := ⟨fun _ _ φ => preP_of φ.1, fun _ _ _ φ₁ φ₂ => same φ₁ φ₂⟩

theorem code_rel : RelCT isa (Two Φ0) code fun _ _ => True :=
  codeG_rel entry_ok (crt_step_rel_false entry_ok) (step_rel_false entry_ok)

theorem code_ct : ConstantTime isa (Proof.Rsa.privateCheckedContract abi frameBytes).pre
    (Proof.Rsa.privateCheckedContract abi frameBytes).pub code :=
  RelCT.constantTime (code_rel.mono (fun s _ ⟨hs, ht, hp⟩ =>
    ⟨dataOf s, ⟨hs, rfl⟩, ⟨ht, (pub_data hp).symm⟩, (same_of (pub_data hp)).sp⟩) fun _ _ h => h)

end VG.Proof.Rsa.PPC64LE.Priv
