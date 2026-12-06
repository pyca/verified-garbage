module

public import VerifiedGarbage.Impl.MlKem.AArch64.Matrix
public import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.DecapsFinal
public import VerifiedGarbage.Proof.MlKem.AArch64.Hybrid.Absorb
import VerifiedGarbage.Proof.Framework.AArch64.CallLink
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlKem.AArch64.FixedHash.Permute
import VerifiedGarbage.Proof.MlDsa.AArch64.PreparedKey.Copy
import VerifiedGarbage.Proof.MlKem.AArch64.Optimized.TableApart
import VerifiedGarbage.Proof.MlKem.MatrixRead

/-!
# ML-KEM on AArch64: decapsulation with `Â` from `dk`

`Kem16P.decapsMat` (`Impl/MlKem/AArch64/Matrix.lean`): `J(z ‖ c)` by the
single-state permutation (`jTop_ok`), the PRF outputs the matrix's pairs
would have computed (`prfTop_ok`), `Â` copied from after the key
(`copyMat_ok`), then `Kem16P.decaps`'s re-encryption and selection.
-/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.Kem16P

open VG VG.AArch64 VG.Proof.MlKem.AArch64
open VG.Proof.MlKem.AArch64.Hybrid (SrcOk hstate dB absorbWords_ok covers_in hstate_full)
open VG.Proof.Sha3.AArch64.Hybrid.X3 (stR)
open VG.Spec.Sha3 (stateAt bytesAt keccakF)

/-- Block `b` of `S` into the third state, a full one by a call: as
`Hybrid.absorbBlock_ok`, the call changing the link registers too. -/
theorem absorbTop_ok (S : Impl.MlKem.AArch64.Hybrid.HSrc) {s : State} {e st : Addr} {E : List Byte}
    {b : Nat} (hS : SrcOk S)
    (he : s.gpr S.r + BitVec.ofNat 64 S.base = e) (hs : s.gpr .x28 = st) (hb : 136 * b < S.len)
    (hE : bytesAt s.mem e S.len = E) (hst : stateAt s.mem st = hstate E b (dB S))
    (hr : Covers [⟨e, S.len⟩] (s.rd ++ s.wr))
    (hw : Covers [stR st] s.wr) (hd : (stR st).Disjoint ⟨e, S.len⟩) :
    WP isa (Impl.MlKem.AArch64.Kem16P.absorbTop S b) s fun t =>
      Keep [.x1, .x9, .x10, .x16, .x17, .x30] s t ∧ Frame [stR st] s.mem t.mem ∧
      keccakF (stateAt t.mem st) = hstate E (b + 1) (dB S) := by
  unfold Impl.MlKem.AArch64.Kem16P.absorbTop
  split
  · rename_i hfull
    have hlim := hS.lim
    have hlen : E.length = S.len := by rw [← hE]; exact VG.Proof.MlKem.bytesAt_length _ _ _
    obtain n1 : Reg.x1 ≠ S.r := by rcases hS.reg with e | e | e <;> rw [e] <;> decide
    refine WP.seq (wp_ptrTo' n1 (by omega_using [hlim, hfull]) fun u ku u1 => ?_)
    rw [← ptr_add, he] at u1
    obtain sub : Region.Sub ⟨e + BitVec.ofNat 64 (136 * b), 136⟩ ⟨e, S.len⟩ :=
      Offset.sub_base e (by omega_using [hfull])
    obtain kl : Keep linkRegs u u.callEntry :=
      ⟨fun r hr => State.callEntry_gpr u hr, rfl, rfl, rfl, fun _ _ => rfl⟩
    refine WP.mono (VG.AArch64.CallLink.WP.callLeaf (rs := []) ⟨by decide, by decide⟩ (absorbWords_ok (s := u.callEntry) (r := .x1)
      (e := e + BitVec.ofNat 64 (136 * b)) (st := st) (eo := 0) (n := 17)
      (by decide) ((kl.gpr _ (by decide)).trans u1)
      ((kl.gpr _ (by decide)).trans ((ku.gpr _ (by decide)).trans hs)) (by decide) (by decide) (by decide)
      (fun w hw' => by
        rw [Nat.zero_add, ptr_add, kl.rd, kl.wr, ku.rd, ku.wr]
        exact covers_in hr (by omega_using [hw', hfull]) (by omega_using [hlim]))
      (by rw [kl.wr, ku.wr]; exact hw) (by rw [ptr_zero]; exact hd.sub_right sub)))
      fun v ⟨⟨kv, fv, sv⟩, _⟩ => ?_
    obtain mu : u.callEntry.mem = s.mem := ku.mem
    refine ⟨((ku.keep.trans kl).trans kv).mono (by simp [linkRegs]), by rw [← mu]; exact fv, ?_⟩
    rw [sv, mu, ptr_zero, hst, show 8 * 17 = 136 from rfl,
      ← VG.Proof.MlKem.bytesAt_slice _ _ hfull, hE]
    exact hstate_full (by omega_using [hlen, hfull])
  · refine WP.mono (Hybrid.absorbBlock_ok S hS he hs hb hE hst hr hw hd) fun t ⟨kt, ft, ht⟩ =>
      ⟨kt.mono (by decide), ft, ht⟩

/-! ## `J(z ‖ c)` in the third state -/

section J
open VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.KEM
open VG.Proof.MlKem.AArch64.Kem
open VG.Proof.MlKem.AArch64.Decaps (deL rhoD gD mD dkD cD jD tailJ_ok)
open VG.Proof.MlKem.AArch64.Hybrid (jM jE jM_ok Stk128 MsgOk stR_sc)

variable {P : KemLay}

/-- After `b` blocks of `z ‖ c` in the third state. -/
structure JT (P : KemLay) (s₀ : State) (b : Nat) (s : State) : Prop where
  kb : KB P (deL P) s₀ s
  x24 : s.gpr .x24 = 1
  rho : bytesAt s.mem (sA (deL P) s₀ SB) 32 = rhoD P s₀
  kp : bytesAt s.mem (sA (deL P) s₀ KP) 32 = (gD P s₀).1
  r : bytesAt s.mem (sA (deL P) s₀ RB) 32 = (gD P s₀).2
  m : bytesAt s.mem (sA (deL P) s₀ MB) 32 = mD P s₀
  msg : bytesAt s.mem ((jM P).reg s₀).base (jM P).S.len = jE P s₀
  hash : stateAt s.mem (kA s₀ (deL P).sc) = hstate (jE P s₀) b (dB (Kem16.jSrc P))

/-- Bytes of `scratch` past the permutation's working space are not written by a step. -/
theorem jt_bytes {s₀ : State} (hp : Pre P (deL P) s₀) {m m' : Mem}
    (hf : Frame [R (kA s₀) (deL P).sc 0 200, R (kA s₀) (deL P).sc 200 512] m m') {o l : Nat}
    (h0 : 712 ≤ o) (h1 : o + l ≤ SV P + 48) :
    bytesAt m' (sA (deL P) s₀ o) l = bytesAt m (sA (deL P) s₀ o) l := by
  have hw := hp.wf
  refine VG.Proof.MlKem.bytesAt_frame hf (fun r hr => ?_) (by lom)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact sdisj hp h1 (by lom) (.inr (by omega_using [h0]))
  · exact sdisj hp h1 (by lom) (.inr (by omega_using [h0]))

/-- **One more block of `z ‖ c`**, absorbed and permuted. -/
theorem jStep (v : Proof.Sha3.AArch64.Permutation) {s₀ s : State} (hp : Pre P (deL P) s₀)
    (hk : Stk128 P (deL P) s₀) (hs : SrcOk (Kem16.jSrc P)) {b : Nat} (hb : 136 * b < (Kem16.jSrc P).len)
    (H : JT P s₀ b s) (hd : Proof.Sha3.AArch64.D8 v.callee.name s) :
    WP isa (.seq (Impl.MlKem.AArch64.Kem16P.absorbTop (Kem16.jSrc P) b) (Kem16.kgPerm v.callee)) s
      fun w => JT P s₀ (b + 1) w ∧ Proof.Sha3.AArch64.D8 v.callee.name w := by
  have hw := hp.wf
  have kb := H.kb
  have mo : MsgOk P (deL P) (jM P) s₀ := jM_ok hp hk hs
  obtain s0 : Safe P (deL P) s₀ (R (kA s₀) (deL P).sc 0 200) := safe_scr hp (by lom)
  obtain s1 : Safe P (deL P) s₀ (R (kA s₀) (deL P).sc 200 512) := safe_scr hp (by lom)
  refine WP.seq (WP.mono_syms (absorbTop_ok (Kem16.jSrc P) hs (mo.reg s kb) kb.x28 hb H.msg H.hash
    (mo.rd s kb) (by rw [stR_sc]; exact cov_s hp kb (by lom)) (by rw [stR_sc]; exact mo.dST))
    fun t ⟨kt, ft, st⟩ ty => ?_)
  rw [stR_sc] at ft
  have dt : Proof.Sha3.AArch64.D8 v.callee.name t := hd.of kt.vcs ty
  obtain kbt := kb.frame kt ft (by decide) fun r hr => by rw [List.mem_singleton.mp hr]; exact s0
  refine WP.mono_syms (VG.Proof.MlKem.AArch64.FixedHash.permute_ok v (hsetup hp kbt (rate := 136) (by decide))
    ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩ dt) fun w ⟨kw, sw⟩ wy => ?_
  obtain e3 : STr .x28 KG.ST t = R (kA s₀) (deL P).sc 0 200 := by simp only [STr, R, kbt.x28, KG.ST]
  obtain e4 : (⟨t.gpr .x28 + BitVec.ofNat 64 KG.WK, 512⟩ : Region) = R (kA s₀) (deL P).sc 200 512 := by
    simp only [R, kbt.x28, KG.WK]
  rw [e3, e4] at kw
  obtain kbw := kbt.call kw fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact s0
    · exact s1
  obtain fw : Frame [R (kA s₀) (deL P).sc 0 200, R (kA s₀) (deL P).sc 200 512] s.mem w.mem :=
    (ft.mono (by simp)).trans kw.frame
  obtain fb : ∀ {o l : Nat}, 712 ≤ o → o + l ≤ SV P + 48 →
      bytesAt w.mem (sA (deL P) s₀ o) l = bytesAt s.mem (sA (deL P) s₀ o) l :=
    fun h0 h1 => jt_bytes hp fw h0 h1
  refine ⟨⟨kbw, (kw.cs .x24 (by decide) (by decide)).trans ((kt.gpr _ (by decide)).trans H.x24),
    by rw [fb (by lom) (by lom)]; exact H.rho, by rw [fb (by lom) (by lom)]; exact H.kp,
    by rw [fb (by lom) (by lom)]; exact H.r, by rw [fb (by lom) (by lom)]; exact H.m,
    by rw [show ((jM P).reg s₀).base = sA (deL P) s₀ (CB P - 32) from rfl,
      show (jM P).S.len = 32 + P.ctLen from rfl, fb (by lom) (by lom)]; exact H.msg,
    ?_⟩, dt.of kw.vcs wy⟩
  rw [kbt.x28, show KG.ST = 0 from rfl, ptr_zero] at sw
  rw [sw, ← st]

/-- **`J(z ‖ c)` in the third state**, every block of `z ‖ c`. -/
theorem jTop_ok (v : Proof.Sha3.AArch64.Permutation) {s₀ s : State} (hp : Pre P (deL P) s₀)
    (hk : Stk128 P (deL P) s₀) (hs : SrcOk (Kem16.jSrc P)) (ho : Hybrid.HashOk P (Kem16.jSrc P))
    (H : JT P s₀ 0 s) (hd : Proof.Sha3.AArch64.D8 v.callee.name s) :
    WP isa (Impl.MlKem.AArch64.Kem16P.jTop v.callee P) s fun w =>
      JT P s₀ (Impl.MlKem.AArch64.Hybrid.blocks (Kem16.jSrc P)) w ∧ Proof.Sha3.AArch64.D8 v.callee.name w := by
  have hpart := ho.part
  refine WPs.seqs (map_range_ne_nil (by simp only [Impl.MlKem.AArch64.Hybrid.blocks]; omega_using []) _)
    (WPs.range (I := fun b w => JT P s₀ b w ∧ Proof.Sha3.AArch64.D8 v.callee.name w)
      (fun b hb _ ⟨Hw, dw⟩ => jStep v hp hk hs (by
        simp only [Impl.MlKem.AArch64.Hybrid.blocks] at hb; omega_using [hb, hpart]) Hw dw) ⟨H, hd⟩)

/-! ## The PRF outputs -/

open VG.Proof.MlKem.AArch64.Noise (rateR Rate128)

/-- After `J(z ‖ c)` and the first `n` PRF outputs in their buffers. -/
structure PT (P : KemLay) (s₀ : State) (n : Nat) (s : State) : Prop where
  kb : KB P (deL P) s₀ s
  x24 : s.gpr .x24 = 1
  d : DOk P s₀ s.mem
  prf : ∀ N < n, PrfAt P (deL P) s₀ s.mem s.mem N

/-- **`J(z ‖ c)` to `JB`**, from the third state. -/
theorem tailT_ok {s₀ s : State} (hp : Pre P (deL P) s₀)
    (H : JT P s₀ (Impl.MlKem.AArch64.Hybrid.blocks (Kem16.jSrc P)) s) :
    WP isa (.block Impl.MlKem.AArch64.Kem16.tailJ) s (PT P s₀ 0) := by
  have hw := hp.wf
  have hst := H.hash
  rw [Hybrid.hstate_done (by
    have hz : (KPke.dkZ P.params (dkD P s₀)).length = 32 := by
      simp only [KPke.dkZ, List.length_take, List.length_drop, VG.Proof.MlKem.bytesAt_length,
        show P.params.k = P.k from rfl, KemLay.dkLen]
      omega_using []
    simp only [jE, List.length_append, hz, cD, VG.Proof.MlKem.bytesAt_length,
      Impl.MlKem.AArch64.Hybrid.blocks, Impl.MlKem.AArch64.Kem16.jSrc]
    omega_using [])] at hst
  refine WP.mono (tailJ_ok hp (n := 0) (Nat.zero_le _) (BInvW.zero H.kb H.x24 H.rho) hst)
    fun t ⟨hB, x24, jb, far, _⟩ => ⟨hB.kb, x24.trans H.x24, ⟨?_, ?_, ?_, jb⟩,
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  · rw [far (by lom) (by decide)]; exact H.kp
  · rw [far (by lom) (by decide)]; exact H.r
  · rw [far (by lom) (by decide)]; exact H.m

/-- What one PRF output writes. -/
abbrev prfW (P : KemLay) (s₀ : State) (N : Nat) : List Region :=
  [R (kA s₀) (deL P).sc 0 200, R (kA s₀) (deL P).sc 200 512,
    R (kA s₀) (deL P).sc (Impl.MlKem.AArch64.Kem16P.bufOff (TP P) N) 128]

/-- A region of `scratch` past the permutation's working space and apart from buffer `N`. -/
theorem prfW_far {s₀ : State} (hp : Pre P (deL P) s₀) {N o l : Nat} (h0 : 712 ≤ o) (h1 : o + l ≤ SV P + 48)
    (hN : Impl.MlKem.AArch64.Kem16P.bufOff (TP P) N + 128 ≤ SV P + 48)
    (h2 : o + l ≤ Impl.MlKem.AArch64.Kem16P.bufOff (TP P) N ∨
      Impl.MlKem.AArch64.Kem16P.bufOff (TP P) N + 128 ≤ o) :
    ∀ r ∈ prfW P s₀ N, (R (kA s₀) (deL P).sc o l).Disjoint r := by
  have hw := hp.wf
  intro r hr
  simp only [prfW, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact sdisj hp h1 (by lom) (.inr (by omega_using [h0]))
  · exact sdisj hp h1 (by lom) (.inr (by omega_using [h0]))
  · exact sdisj hp h1 hN h2

/-- **`PRF₂(r, N)` into buffer `N`.** -/
theorem prfTop_ok (v : Proof.Sha3.AArch64.Permutation) {s₀ s : State} (hp : Pre P (deL P) s₀)
    {N : Nat} (hN : N < 256) (hb' : Impl.MlKem.AArch64.Kem16P.bufOff (TP P) N + 128 ≤ SV P)
    (hbo : Impl.MlKem.AArch64.Kem16P.bufOff (TP P) N < 65536)
    (H : PT P s₀ N s) (hd : Proof.Sha3.AArch64.D8 v.callee.name s) :
    WP isa (Impl.MlKem.AArch64.Kem16P.prfTop v.callee P N) s
      fun w => PT P s₀ (N + 1) w ∧ Proof.Sha3.AArch64.D8 v.callee.name w := by
  have hw := hp.wf
  have kb := H.kb
  obtain hb : Impl.MlKem.AArch64.Kem16P.bufOff (TP P) N + 128 ≤ SV P + 48 := by omega_using [hb']
  obtain s0 : Safe P (deL P) s₀ (R (kA s₀) (deL P).sc 0 200) := safe_scr hp (by lom)
  obtain s1 : Safe P (deL P) s₀ (R (kA s₀) (deL P).sc 200 512) := safe_scr hp (by lom)
  obtain bf : Impl.MlKem.AArch64.Kem16P.bufOff (TP P) N = TP P + 168 * N := rfl
  obtain tp : 1048 ≤ TP P := by lom
  obtain s2 : Safe P (deL P) s₀ (R (kA s₀) (deL P).sc (Impl.MlKem.AArch64.Kem16P.bufOff (TP P) N) 128) :=
    safe_scr hp hb'
  obtain rR : R (kA s₀) (deL P).sc RB 32 = ⟨sA (deL P) s₀ RB, 32⟩ := rfl
  unfold Impl.MlKem.AArch64.Kem16P.prfTop
  refine WPs.seqs (List.cons_ne_nil _ _) ?_
  -- `r` and `N`
  have prep : WP isa (.block (Impl.MlKem.AArch64.ptrTo .x1 .x28 RB ++
      [.movz .x .x2 (BitVec.ofNat 16 (N + 0x1f00)) 0])) s fun u =>
      Only [.x1, .x2] s u ∧ u.gpr .x1 = sA (deL P) s₀ RB ∧ u.gpr .x2 = BitVec.ofNat 64 (N + 0x1f00) :=
    wp_ptrTo (by decide) (by decide) fun u hu e => wp_movz fun v hv e' => wp_nil
      ⟨hu.trans hv, by rw [hv.get .x1, e, kb.x28], e'.trans (imm16_eq (by omega_using [hN]))⟩
  refine WPs.cons (WP.mono_syms prep fun u ⟨ku, u1, u2⟩ uy => ?_)
  obtain kbu := kb.block ku.keep ku.mem (by decide)
  obtain kl : Keep linkRegs u u.callEntry :=
    ⟨fun r hr => State.callEntry_gpr u hr, rfl, rfl, rfl, fun _ _ => rfl⟩
  obtain e28 : u.callEntry.gpr .x28 = kA s₀ (deL P).sc := (kl.gpr _ (by decide)).trans kbu.x28
  -- its padded block
  refine WPs.cons (WP.mono_syms (VG.AArch64.CallLink.WP.callLeaf (rs := []) ⟨by decide, by decide⟩
    (prfBlock_ok (N := N) ((kl.gpr _ (by decide)).trans u1) ((kl.gpr _ (by decide)).trans u2)
      (by rw [e28, stR_sc, kl.wr]; exact cov_s hp kbu (by lom))
      (by rw [e28, stR_sc, ← rR]; exact sdisj hp (by lom) (by lom) (.inl (by decide)))
      (by rw [kl.rd, kl.wr, ← rR]; exact cov_sr hp kbu (by lom))))
    fun t ⟨⟨kt, ft, st⟩, _⟩ ty => ?_)
  rw [e28, stR_sc] at ft
  rw [e28] at st
  obtain kt' : Keep ([.x9] ++ linkRegs) u t := (kl.trans kt).mono (by simp [linkRegs])
  obtain kbt := kbu.frame kt' (by rw [State.callEntry_mem] at ft; exact ft) (by decide)
    fun r hr => by rw [List.mem_singleton.mp hr]; exact s0
  have dt : Proof.Sha3.AArch64.D8 v.callee.name t :=
    hd.of (fun r hr => (kt'.vcs r hr).trans (ku.vcs r hr)) (ty.trans uy)
  -- the permutation
  refine WPs.cons (WP.mono_syms (VG.Proof.MlKem.AArch64.FixedHash.permute_ok v
    (hsetup hp kbt (rate := 136) (by decide)) ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩ dt) fun w ⟨kw, sw⟩ wy => ?_)
  obtain e3 : STr .x28 KG.ST t = R (kA s₀) (deL P).sc 0 200 := by simp only [STr, R, kbt.x28, KG.ST]
  obtain e4 : (⟨t.gpr .x28 + BitVec.ofNat 64 KG.WK, 512⟩ : Region) = R (kA s₀) (deL P).sc 200 512 := by
    simp only [R, kbt.x28, KG.WK]
  rw [e3, e4] at kw
  rw [kbt.x28, show KG.ST = 0 from rfl, ptr_zero] at sw
  obtain kbw := kbt.call kw fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact s0
    · exact s1
  have dw : Proof.Sha3.AArch64.D8 v.callee.name w := dt.of kw.vcs wy
  -- buffer `N`
  refine WPs.cons (WP.mono_syms (wp_ptrTo' (by decide) hbo fun u ku u2 => (show ∃ _ : Only [.x2] w u, _ from
    ⟨ku, u2⟩)) fun x ⟨kx, x2⟩ xy => ?_)
  obtain kbx := kbw.block kx.keep kx.mem (by decide)
  obtain kl' : Keep linkRegs x x.callEntry :=
    ⟨fun r hr => State.callEntry_gpr x hr, rfl, rfl, rfl, fun _ _ => rfl⟩
  obtain f28 : x.callEntry.gpr .x28 = kA s₀ (deL P).sc := (kl'.gpr _ (by decide)).trans kbx.x28
  refine WPs.cons (WP.mono_syms (VG.AArch64.CallLink.WP.callLeaf (rs := []) ⟨by decide, by decide⟩
    (prfOut_ok (st := kA s₀ (deL P).sc) (Bf := sA (deL P) s₀ (Impl.MlKem.AArch64.Kem16P.bufOff (TP P) N))
      (S := keccakF (Noise.seedState s.mem (sA (deL P) s₀ RB) N))
      f28 ((kl'.gpr _ (by decide)).trans (by rw [x2, kbw.x28]))
      (by rw [State.callEntry_mem, kx.mem, sw, st, State.callEntry_mem, ku.mem]) (by rw [stR_sc, kl'.rd, kl'.wr]; exact cov_sr hp kbx (by lom))
      (by rw [kl'.wr]; exact cov_s hp kbx hb)
      (by rw [stR_sc]; exact sdisj hp (by lom) hb (.inl (by omega_using [tp, bf])))))
    fun y ⟨⟨ky, fy, ry⟩, _⟩ yy => ?_)
  obtain ky' : Keep ([.x9] ++ linkRegs) x y := (kl'.trans ky).mono (by simp [linkRegs])
  rw [State.callEntry_mem] at fy
  obtain kby := kbx.frame ky' fy (by decide) fun r hr => by rw [List.mem_singleton.mp hr]; exact s2
  -- the frame of the whole step
  obtain fs : Frame (prfW P s₀ N) s.mem y.mem := by
    have f1 : Frame [R (kA s₀) (deL P).sc 0 200] s.mem t.mem := by
      rw [← ku.mem, ← State.callEntry_mem u]; exact ft
    have f3 : Frame (prfW P s₀ N) w.mem y.mem := by
      rw [kx.mem] at fy
      refine fy.mono fun r hr => ?_
      rw [List.mem_singleton.mp hr]; exact .tail _ (.tail _ (.head _))
    exact ((f1.mono (by simp)).trans (kw.frame.mono (by simp))).trans f3
  obtain fb : ∀ {o l : Nat}, 712 ≤ o → o + l ≤ TP P →
      bytesAt y.mem (sA (deL P) s₀ o) l = bytesAt s.mem (sA (deL P) s₀ o) l := fun h0 h1 =>
    VG.Proof.MlKem.bytesAt_frame fs (prfW_far hp h0 (by lom) hb (.inl (by omega_using [h1, bf])))
      (by lom)
  obtain seed : ∀ M, Noise.seedState y.mem (sA (deL P) s₀ RB) M = Noise.seedState s.mem (sA (deL P) s₀ RB) M :=
    fun M => seedState_frame fs (prfW_far hp (by decide) (by lom) hb (.inl (by lom [tp, bf])))
  obtain seedU : Noise.seedState u.callEntry.mem (sA (deL P) s₀ RB) N = Noise.seedState s.mem (sA (deL P) s₀ RB) N := by
    rw [State.callEntry_mem, ku.mem]
  refine ⟨⟨kby, (ky'.gpr _ (by decide)).trans ((kx.gpr _ (by decide)).trans
      ((kw.cs .x24 (by decide) (by decide)).trans ((kt'.gpr _ (by decide)).trans ((ku.gpr _ (by decide)).trans H.x24)))),
    ⟨by rw [fb (by decide) (by lom [tp])]; exact H.d.kp, by rw [fb (by decide) (by lom [tp])]; exact H.d.r,
      by rw [fb (by decide) (by lom [tp])]; exact H.d.m, by rw [fb (by decide) (by lom [tp])]; exact H.d.jb⟩,
    fun M hM => ?_⟩, ((dw.of kx.vcs xy).of ky'.vcs yy)⟩
  show Rate128 _ _ _
  rw [seed M]
  rcases (by omega_using [hM] : M < N ∨ M = N) with hM | rfl
  · obtain bm : Impl.MlKem.AArch64.Kem16P.bufOff (TP P) M = TP P + 168 * M := rfl
    exact rate128_frame (H.prf M hM) fs (prfW_far hp (by omega_using [bm, tp])
      (by omega_using [bm, bf, hb, hM]) hb (.inl (by omega_using [hM, bf, bm])))
  · exact ry

/-- **The PRF outputs** `0, …, n - 1`, each into its buffer. -/
theorem prfsTop_ok (v : Proof.Sha3.AArch64.Permutation) {s₀ s : State} (hp : Pre P (deL P) s₀) {n : Nat}
    (hn : 1 ≤ n) (hroom : ∀ N < n, N < 256 ∧ Impl.MlKem.AArch64.Kem16P.bufOff (TP P) N + 128 ≤ SV P ∧
      Impl.MlKem.AArch64.Kem16P.bufOff (TP P) N < 65536)
    (H : PT P s₀ 0 s) (hd : Proof.Sha3.AArch64.D8 v.callee.name s) :
    WP isa (Impl.MlKem.AArch64.seqs ((List.range n).map (Impl.MlKem.AArch64.Kem16P.prfTop v.callee P))) s
      fun t => PT P s₀ n t ∧ Proof.Sha3.AArch64.D8 v.callee.name t :=
  WPs.seqs (map_range_ne_nil hn _)
    (WPs.range (I := fun N w => PT P s₀ N w ∧ Proof.Sha3.AArch64.D8 v.callee.name w)
      (fun N hN _ ⟨Hw, dw⟩ => prfTop_ok v hp (hroom N hN).1 (hroom N hN).2.1 (hroom N hN).2.2 Hw dw) ⟨H, hd⟩)

/-! ## `Â` after the key -/

/-- The bytes of `Â` after the key in `dk`. -/
abbrev tlR (P : KemLay) (s₀ : State) : Region := R (kA s₀) 0 P.dkLen (512 * (P.k * P.k))

/-- Entry `e` of `Â` after the key. -/
abbrev tE (P : KemLay) (s₀ : State) (e : Nat) : Addr := kA s₀ 0 + BitVec.ofNat 64 (P.dkLen + 512 * e)

/-- `dk` is followed by `Â`, which the function may read and never writes. -/
structure TailPre (P : KemLay) (s₀ : State) : Prop where
  rd : (⟨kA s₀ 0, P.dkLen + (512 * (P.k * P.k) + 8)⟩ : Region) ∈ s₀.rd
  len : P.dkLen + (512 * (P.k * P.k) + 8) < 2 ^ 64
  wr : ∀ r ∈ s₀.wr, (tlR P s₀).Disjoint r
  stk : (tlR P s₀).Disjoint (below s₀.sp 128)

/-- Entry `e` of `Â` is within the bytes after the key. -/
theorem tE_sub {s₀ : State} {e : Nat} (he : e < P.k * P.k) : Region.Sub ⟨tE P s₀ e, 512⟩ (tlR P s₀) :=
  R.sub2 (Nat.le_add_right _ _) (by have := mul_succ_le (a := 512) he; omega_using [this])

/-- The entries of `Â` as they are in `m₀`. -/
def TailAt (P : KemLay) (s₀ : State) (m₀ m : Mem) : Prop :=
  ∀ e < P.k * P.k, bytesAt m (tE P s₀ e) 512 = bytesAt m₀ (tE P s₀ e) 512

theorem TailAt.frame {s₀ : State} (ht : TailPre P s₀) {m₀ m m' : Mem} (h : TailAt P s₀ m₀ m)
    (hf : Frame (s₀.wr ++ [below s₀.sp 128]) m m') : TailAt P s₀ m₀ m' := fun e he => by
  rw [← h e he]
  refine VG.Proof.MlKem.bytesAt_frame hf (fun r hr => ?_) (by decide)
  rcases List.mem_append.mp hr with hr | hr
  · exact (ht.wr r hr).sub_left (tE_sub he)
  · rw [List.mem_singleton.mp hr]; exact ht.stk.sub_left (tE_sub he)

/-- Code whose calls go at most 8 frames deep keeps `Â` after the key. -/
theorem WP.tail {s₀ : State} (ht : TailPre P s₀) {m₀ : Mem} {c : Prog isa} {s : State} {Q : State → Prop}
    (h : WP isa c s Q) (hn : c.aarch64Depth ≤ 8) (hw : s.wr = s₀.wr) (hsp : s.sp = s₀.sp)
    (hT : TailAt P s₀ m₀ s.mem) : WP isa c s fun t => Q t ∧ TailAt P s₀ m₀ t.mem := by
  obtain ⟨tr, t, he, hq⟩ := h
  refine ⟨tr, t, he, hq, hT.frame ht ?_⟩
  have hf := Frame.below_mono (VG.AArch64.Exec.frameSp he (by omega_using [hn])) (b := 128)
    (by omega_using [hn]) (by decide)
  rwa [hw, hsp] at hf

/-- After the first `i` entries of `Â` copied to `scratch`. -/
structure MC (P : KemLay) (s₀ : State) (m₀ : Mem) (n i : Nat) (s : State) : Prop where
  pt : PT P s₀ n s
  tl : TailAt P s₀ m₀ s.mem
  cp : ∀ e < i, bytesAt s.mem (aP (deL P) s₀ e) 512 = bytesAt m₀ (tE P s₀ e) 512

/-- **Entry `i` of `Â`**, from after the key to its slot of `scratch`. -/
theorem copyM_ok {s₀ : State} (hp : Pre P (deL P) s₀) (ht : TailPre P s₀) {m₀ : Mem} {n i : Nat}
    (hi : i < P.k * P.k)
    (hroom : ∀ N < n, Impl.MlKem.AArch64.Kem16P.bufOff (TP P) N + 128 ≤ SV P + 48) (s : State)
    (H : MC P s₀ m₀ n i s) :
    WP isa (Impl.MlDsa.AArch64.PreparedKey.copy (.x28, AH + 1024 * i) (.x25, P.dkLen + 512 * i) 512) s
      (MC P s₀ m₀ n (i + 1)) := by
  have hw := hp.wf
  have kb := H.pt.kb
  obtain hi' : 1024 * i + 1024 ≤ 1024 * (P.k * P.k) := mul_succ_le hi
  obtain yh : YH P = AH + 1024 * (P.k * P.k) := rfl
  obtain tp : AH + 1024 * (P.k * P.k) + 1024 ≤ TP P := by lom [yh]
  obtain sv : TP P ≤ SV P := by lom
  obtain hs : AH + 1024 * i + 512 ≤ SV P := by omega_using [hi', tp, sv]
  obtain msc : (⟨kA s₀ (deL P).sc, (deL P).len (deL P).sc⟩ : Region) ∈ s₀.wr := by
    rw [hp.wr]; exact List.mem_map_of_mem (List.mem_range'_1.mpr ⟨hp.scw, hp.scb⟩)
  rw [hp.scl] at msc
  obtain dsub : Region.Sub (R (kA s₀) (deL P).sc (AH + 1024 * i) 512) ⟨kA s₀ (deL P).sc, P.scl⟩ :=
    R.sub (by have := hp.fs (L := deL P) (o := AH + 1024 * i) (l := 512) (by omega_using [hs]); rw [hp.scl] at this; exact this)
  obtain sep : (tlR P s₀).Disjoint (R (kA s₀) (deL P).sc (AH + 1024 * i) 512) :=
    (ht.wr _ msc).sub_right dsub
  have h := VG.Proof.MlDsa.AArch64.PreparedKey.copy_core (dst := (.x28, AH + 1024 * i))
    (src := (.x25, P.dkLen + 512 * i)) (n := 32) (by decide) (by decide) (show Reg.x28 ∈ _ by decide)
    (show Reg.x25 ∈ _ by decide) s
    (by
      show InRegions _ (s.gpr .x25 + BitVec.ofNat 64 (P.dkLen + 512 * i)) _
      rw [kb.x25, kb.rd]
      exact ⟨_, List.mem_append_left _ ht.rd,
        contains_off (by have := mul_succ_le (a := 512) hi; omega_using [this]) ht.len⟩)
    (by
      show InRegions _ (s.gpr .x28 + BitVec.ofNat 64 (AH + 1024 * i)) _
      rw [kb.x28]
      exact cov_s hp kb (by omega_using [hs]) _ _ ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩)
    (by
      show Region.Disjoint ⟨s.gpr .x25 + BitVec.ofNat 64 (P.dkLen + 512 * i), _⟩
        ⟨s.gpr .x28 + BitVec.ofNat 64 (AH + 1024 * i), _⟩
      rw [kb.x25, kb.x28]
      exact sep.sub_left (tE_sub hi))
  refine WP.mono h fun v ⟨hb, hf, hk⟩ => ?_
  obtain ed : VG.Proof.MlDsa.AArch64.pa s (.x28, AH + 1024 * i) = aP (deL P) s₀ i := by
    simp only [VG.Proof.MlDsa.AArch64.pa, kb.x28]
  obtain es : VG.Proof.MlDsa.AArch64.pa s (.x25, P.dkLen + 512 * i) = tE P s₀ i := by
    simp only [VG.Proof.MlDsa.AArch64.pa, kb.x25]; rfl
  rw [ed, es] at hb
  rw [ed] at hf
  have hf' : Frame [R (kA s₀) (deL P).sc (AH + 1024 * i) 512] s.mem v.mem := hf
  obtain kbv := kb.frame hk hf' (by decide) fun r hr => by
    rw [List.mem_singleton.mp hr]; exact safe_scr hp hs
  obtain fb : ∀ {o l : Nat}, o + l ≤ SV P + 48 → (o + l ≤ AH + 1024 * i ∨ AH + 1024 * i + 512 ≤ o) →
      bytesAt v.mem (sA (deL P) s₀ o) l = bytesAt s.mem (sA (deL P) s₀ o) l := fun h1 h2 =>
    VG.Proof.MlKem.bytesAt_frame hf' (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact sdisj hp h1 (by omega_using [hs]) h2) (by lom)
  refine ⟨⟨kbv, (hk.gpr _ (by decide)).trans H.pt.x24,
    ⟨by rw [fb (by lom) (by lom)]; exact H.pt.d.kp, by rw [fb (by lom) (by lom)]; exact H.pt.d.r,
      by rw [fb (by lom) (by lom)]; exact H.pt.d.m, by rw [fb (by lom) (by lom)]; exact H.pt.d.jb⟩,
    fun N hN => ?_⟩, fun e he => ?_, fun e he => ?_⟩
  · obtain bn : Impl.MlKem.AArch64.Kem16P.bufOff (TP P) N = TP P + 168 * N := rfl
    obtain lo : AH + 1024 * i + 512 ≤ Impl.MlKem.AArch64.Kem16P.bufOff (TP P) N := by
      omega_using [bn, tp, hi']
    show Rate128 _ _ _
    obtain rR : R (kA s₀) (deL P).sc RB 32 = ⟨sA (deL P) s₀ RB, 32⟩ := rfl
    rw [seedState_frame hf' fun r hr => by
      rw [List.mem_singleton.mp hr, ← rR]; exact sdisj hp (by lom) (by omega_using [hs]) (.inl (by lom))]
    exact rate128_frame (H.pt.prf N hN) hf' fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact sdisj hp (o₁ := Impl.MlKem.AArch64.Kem16P.bufOff (TP P) N) (l₁ := 128) (hroom N hN)
        (by omega_using [hs]) (.inr lo)
  · rw [← H.tl e he]
    exact VG.Proof.MlKem.bytesAt_frame hf' (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact sep.sub_left (tE_sub he)) (by decide)
  · rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
    · obtain he' : 1024 * e + 1024 ≤ 1024 * i := mul_succ_le he
      rw [fb (by omega_using [he', hs]) (.inl (by omega_using [he']))]
      exact H.cp e he
    · exact hb.trans (H.tl e hi)

/-- **`Â` from after the key**, every entry to its slot of `scratch`. -/
theorem copyMat_ok {s₀ : State} (hp : Pre P (deL P) s₀) (ht : TailPre P s₀) {m₀ : Mem} {n : Nat}
    (hk1 : 1 ≤ P.k * P.k)
    (hroom : ∀ N < n, Impl.MlKem.AArch64.Kem16P.bufOff (TP P) N + 128 ≤ SV P + 48) {s : State}
    (H : PT P s₀ n s) (hT : TailAt P s₀ m₀ s.mem) :
    WP isa (Impl.MlKem.AArch64.Kem16P.copyMat P) s (MC P s₀ m₀ n (P.k * P.k)) :=
  WPs.seqs (map_range_ne_nil hk1 _) (WPs.range (I := MC P s₀ m₀ n)
    (fun _ hi v hv => copyM_ok hp ht hi hroom v hv) ⟨H, hT, fun _ h => absurd h (Nat.not_lt_zero _)⟩)

end J

end VG.Proof.MlKem.AArch64.Kem16P

/-! ## Correctness -/

namespace VG.Proof.MlKem.AArch64.Kem16P

open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.KEM VG.Proof.MlKem.AArch64
open VG.Proof.MlKem.AArch64.Kem
open VG.Proof.MlKem.AArch64.Decaps
open VG.Proof.MlKem.AArch64.Hybrid (Stk128 HashOk SrcOk TStk WP.tables128)
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlKem

variable {P : KemLay} {prf : Nat → Nat → Prog isa}

/-- **The decapsulation with `Â` from after the key is correct**: it leaves
`decaps`'s result, re-encrypting with the matrix `a` that `dk` is followed by. -/
theorem decapsMat_correct (hash : FixedHash.HashFn) (v : Proof.Sha3.AArch64.Permutation)
    (valid : PrfValidW P (deL P) prf v.callee.name)
    (hG : FixedHash.HashCorrect hash v.callee.name .x28 KEM.ST KEM.WK 72 6
      [⟨.x28,KEM.MB,32⟩,⟨.x25,768*P.k+32,32⟩] [⟨.x28,KEM.KP,32⟩,⟨.x28,KEM.RB,32⟩])
    {s₀ : State} (hp : Pre P (deL P) s₀) (hk : Stk128 P (deL P) s₀)
    (hs : SrcOk (Impl.MlKem.AArch64.Kem16.jSrc P))
    (ho : HashOk P (Impl.MlKem.AArch64.Kem16.jSrc P)) (h8 : 8 * (P.ctLen / 8) = P.ctLen)
    (hr : Noise.Room P) (hc : Calls P) (tables : Optimized.Tables s₀) (ts : TStk s₀)
    (ht : TailPre P s₀) {a : Nat → Nat → Poly}
    (ha : ∀ e < P.k * P.k, PolyIsW 16 s₀.mem (tE P s₀ e) (a (e / P.k) (e % P.k)))
    (hk1 : 1 ≤ P.k * P.k)
    (hpl : 2 * P.k ≤ Impl.MlKem.AArch64.Kem16P.placed P
      (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Kem16.jSrc P)))
    (hroom : ∀ N < Impl.MlKem.AArch64.Kem16P.placed P
      (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Kem16.jSrc P)),
      N < 256 ∧ Impl.MlKem.AArch64.Kem16P.bufOff (TP P) N + 128 ≤ SV P ∧
      Impl.MlKem.AArch64.Kem16P.bufOff (TP P) N < 65536)
    (depthA : (Impl.MlKem.AArch64.FixedHashDecaps.deStartUsing hash P).aarch64Depth ≤ 1)
    (depthJ : (Impl.MlKem.AArch64.Kem16P.jTop v.callee P).aarch64Depth ≤ 8)
    (depthP : (Impl.MlKem.AArch64.seqs ((List.range (Impl.MlKem.AArch64.Kem16P.placed P
      (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Kem16.jSrc P)))).map
        (Impl.MlKem.AArch64.Kem16P.prfTop v.callee P))).aarch64Depth ≤ 8)
    (depthC : (Impl.MlKem.AArch64.Kem16P.copyMat P).aarch64Depth ≤ 8)
    (h8d : Proof.Sha3.AArch64.D8 v.callee.name s₀) :
    WP isa (Impl.MlKem.AArch64.Kem16P.decapsMat hash prf v.callee P) s₀ fun t =>
      abiPreserved s₀ t ∧ ∃ mB : Mem, (∀ i < P.k, ∀ j < P.k, aMW true P (deL P) s₀ mB i j = a i j) ∧
        DoneW P s₀ mB 1 t := by
  have hw := hp.wf
  have scratch0 : Covers [⟨kA s₀ (deL P).sc,P.scl⟩] s₀.wr := by
    have hh := cov_w₀ hp (b:=(deL P).sc) (o:=0) (l:=P.scl) ⟨hp.scw,hp.scb⟩
      (by rw [hp.scl]; omega_using [])
    simpa only [R,ptr_zero] using hh
  unfold Impl.MlKem.AArch64.Kem16P.decapsMat
  refine WPs.seqs (List.cons_ne_nil _ _) ?_
  -- `m'`, `G` and `z ‖ c`
  refine WPs.cons (WP.mono_syms (WP.tail ht (Optimized.WP.tablesDepth (start_using_ok hash hG hp hc
    tables.transforms tables.gamma tables.gammaRead (Optimized.apart_of_covers tables.gammaApart scratch0) h8d)
    tables depthA) (by omega_using [depthA]) rfl rfl fun _ _ => rfl) fun uA ⟨⟨hA, ta⟩, tA⟩ syA => ?_)
  have tsA : TStk uA := ts.of syA (by rw [hA.kb.sp])
  refine WPs.cons (WP.mono_syms (WP.tail ht (Optimized.WP.tablesDepth (Hybrid.startJ_ok hp h8 hA) ta
    (Nat.zero_le _)) (Nat.zero_le _) hA.kb.wr hA.kb.sp tA) fun sJ ⟨⟨hJ, tj⟩, tJ⟩ syJ => ?_)
  have tsJ : TStk sJ := tsA.of syJ (by rw [hJ.a.kb.sp, hA.kb.sp])
  have j0 : JT P s₀ 0 sJ := ⟨hJ.a.kb, hJ.a.x24, hJ.a.rho, hJ.a.kp, hJ.a.r, hJ.a.m, hJ.msg,
    by rw [Hybrid.hstate_zero]; exact hJ.zero⟩
  -- `J(z ‖ c)`
  refine WPs.cons (WP.mono_syms (WP.tail ht (WP.tables128 (jTop_ok v hp hk hs ho j0
    (h8d.of hJ.a.kb.vcs (syJ.trans syA))) tj tsJ depthJ) depthJ hJ.a.kb.wr hJ.a.kb.sp tJ)
    fun u ⟨⟨⟨hU, _⟩, tu⟩, tlU⟩ syU => ?_)
  have tsU : TStk u := tsJ.of syU (by rw [hU.kb.sp, hJ.a.kb.sp])
  refine WPs.cons (WP.mono_syms (WP.tail ht (WP.tables128 (tailT_ok hp hU) tu tsU (Nat.zero_le _))
    (Nat.zero_le _) hU.kb.wr hU.kb.sp tlU) fun u₁ ⟨⟨h₁, t₁⟩, tl₁⟩ sy₁ => ?_)
  have ts₁ : TStk u₁ := tsU.of sy₁ (by rw [h₁.kb.sp, hU.kb.sp])
  -- the PRF outputs
  refine WPs.cons (WP.mono_syms (WP.tail ht (WP.tables128 (prfsTop_ok v hp (by lom [hpl]) hroom h₁
    (h8d.of h₁.kb.vcs (sy₁.trans (syU.trans (syJ.trans syA))))) t₁ ts₁ depthP) depthP h₁.kb.wr h₁.kb.sp tl₁)
    fun u₂ ⟨⟨⟨h₂, _⟩, t₂⟩, tl₂⟩ sy₂ => ?_)
  have ts₂ : TStk u₂ := ts₁.of sy₂ (by rw [h₂.kb.sp, h₁.kb.sp])
  -- `Â`
  refine WPs.cons (WP.mono_syms (WP.tables128 (copyMat_ok hp ht hk1
    (fun N hN => by have := (hroom N hN).2.1; omega_using [this]) h₂ tl₂) t₂ ts₂ depthC)
    fun sB ⟨hB, tb⟩ syB => ?_)
  -- the re-encryption, the comparison and the selection
  have red : ∀ e < P.k * P.k, PolyIsW 16 sB.mem (aP (deL P) s₀ e) (a (e / P.k) (e % P.k)) := fun e he =>
    polyIsW16_of_bytesAt (ha e he) (hB.cp e he)
  refine WPs.single (WP.mono (fused_c_P_ok valid hp hr hc hpl tb.transforms hB.pt.kb
    (fun hi hj => (red _ (ij_lt hi hj)).1) hB.pt.d tb.gamma tb.gammaRead tb.gammaApart tb.gammaStack
    (fun N hN => hB.pt.prf N (Nat.lt_of_lt_of_le hN (Nat.min_le_left _ _)))
    (h8d.of hB.pt.kb.vcs (syB.trans (sy₂.trans (sy₁.trans (syU.trans (syJ.trans syA)))))))
    fun t ht' => ⟨ht'.abi, sB.mem, fun i hi j hj => ?_, by rw [hB.pt.x24] at ht'; exact ht'⟩)
  obtain ⟨e1, e2⟩ := ij_div (i := i) hj
  have r := (red _ (ij_lt hi hj)).2
  rw [e1, e2] at r
  exact r

end VG.Proof.MlKem.AArch64.Kem16P

end
