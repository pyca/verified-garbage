module

public import VerifiedGarbage.Impl.MlKem.AArch64.Matrix
public import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.DecapsFinal
public import VerifiedGarbage.Proof.MlKem.AArch64.Hybrid.Absorb
public import VerifiedGarbage.Proof.AesGcm.AArch64.RelBase
import VerifiedGarbage.Proof.Framework.AArch64.CallLink
import VerifiedGarbage.Proof.MlKem.AArch64.Hybrid.StepTiming
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AArch64.SimdMem64
import VerifiedGarbage.Proof.MlKem.AArch64.FixedHash.Permute
import VerifiedGarbage.Proof.MlDsa.AArch64.PreparedKey.Copy
import VerifiedGarbage.Proof.MlKem.AArch64.Optimized.TableApart
import VerifiedGarbage.Proof.MlKem.MatrixRead
meta import VerifiedGarbage.Impl.MlKem.AArch64.Matrix
meta import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.DecapsFinal
meta import VerifiedGarbage.Proof.MlKem.AArch64.Hybrid.Absorb
meta import VerifiedGarbage.Proof.AesGcm.AArch64.RelBase
meta import VerifiedGarbage.Proof.Framework.AArch64.CallLink
meta import VerifiedGarbage.Proof.MlKem.AArch64.Hybrid.StepTiming
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.AArch64.SimdMem64
meta import VerifiedGarbage.Proof.MlKem.AArch64.FixedHash.Permute
meta import VerifiedGarbage.Proof.MlDsa.AArch64.PreparedKey.Copy
meta import VerifiedGarbage.Proof.MlKem.AArch64.Optimized.TableApart
meta import VerifiedGarbage.Proof.MlKem.MatrixRead

/-!
# ML-KEM on AArch64: decapsulation with `Â` from `dk`

`Kem16P.decapsMat` (`Impl/MlKem/AArch64/Matrix.lean`): the PRF outputs the
matrix's pairs would have computed, two by each call of the three-state
permutation that absorbs a block of `z ‖ c` (`jPrfs_ok`), the rest of
`J(z ‖ c)` by the single-state permutation (`jTopFrom_ok`), then
`Kem16P.decaps`'s re-encryption, reading `Â` after the key (`dkM`), and
selection. The calls leak only public pointers (`jPrfs_relCT`).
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
    (he : s.gpr S.r + BitVec.ofNat 64 S.base = e) (hs : s.gpr .x27 = st) (hb : 136 * b < S.len)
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
    (hf : Frame [R (kA s₀) (deL P).sc 0 200, R (kA s₀) (deL P).sc 200 512, below s₀.sp 48] m m') {o l : Nat}
    (h0 : 712 ≤ o) (h1 : o + l ≤ SV P + 48) :
    bytesAt m' (sA (deL P) s₀ o) l = bytesAt m (sA (deL P) s₀ o) l := by
  have hw := hp.wf
  refine VG.Proof.MlKem.bytesAt_frame hf (fun r hr => ?_) (by lom)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact sdisj hp h1 (by lom) (.inr (by omega_using [h0]))
  · exact sdisj hp h1 (by lom) (.inr (by omega_using [h0]))
  · exact below_R hp hp.scb (hp.fs h1)

/-- **One more block of `z ‖ c`**, absorbed and permuted. -/
theorem jStep (v : Proof.Sha3.AArch64.Permutation) {s₀ s : State} (hp : Pre P (deL P) s₀)
    (hk : Stk128 P (deL P) s₀) (hs : SrcOk (Kem16.jSrc P)) {b : Nat} (hb : 136 * b < (Kem16.jSrc P).len)
    (H : JT P s₀ b s) (hd : Proof.Sha3.AArch64.D8 v.callee.name s) :
    WP isa (.seq (Impl.MlKem.AArch64.Kem16P.absorbTop (Kem16.jSrc P) b) (Kem16.kgPerm v.callee)) s
      fun w => JT P s₀ (b + 1) w ∧ Proof.Sha3.AArch64.D8 v.callee.name w ∧
        Frame [R (kA s₀) (deL P).sc 0 200, R (kA s₀) (deL P).sc 200 512, below s₀.sp 48] s.mem w.mem := by
  have hw := hp.wf
  have kb := H.kb
  have mo : MsgOk P (deL P) (jM P) s₀ := jM_ok hp hk hs
  obtain s0 : Safe P (deL P) s₀ (R (kA s₀) (deL P).sc 0 200) := safe_scr hp (by lom)
  obtain s1 : Safe P (deL P) s₀ (R (kA s₀) (deL P).sc 200 512) := safe_scr hp (by lom)
  refine WP.seq (WP.mono_syms (absorbTop_ok (Kem16.jSrc P) hs (mo.reg s kb) kb.x27 hb H.msg H.hash
    (mo.rd s kb) (by rw [stR_sc]; exact cov_s hp kb (by lom)) (by rw [stR_sc]; exact mo.dST))
    fun t ⟨kt, ft, st⟩ ty => ?_)
  rw [stR_sc] at ft
  have dt : Proof.Sha3.AArch64.D8 v.callee.name t := hd.of kt.vcs ty
  obtain kbt := kb.frame kt ft (by decide) fun r hr => by rw [List.mem_singleton.mp hr]; exact s0
  refine WP.mono_syms (VG.Proof.MlKem.AArch64.FixedHash.permute_ok v (hsetup hp kbt (rate := 136) (by decide))
    ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩ dt) fun w ⟨kw, sw⟩ wy => ?_
  obtain e3 : STr .x27 KG.ST t = R (kA s₀) (deL P).sc 0 200 := by simp only [STr, R, kbt.x27, KG.ST]
  obtain e4 : (⟨t.gpr .x27 + BitVec.ofNat 64 KG.WK, 512⟩ : Region) = R (kA s₀) (deL P).sc 200 512 := by
    simp only [R, kbt.x27, KG.WK]
  rw [e3, e4] at kw
  obtain kbw := kbt.call kw fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact s0
    · exact s1
    · rw [kbt.sp]; exact safe_below hp
  obtain fw : Frame [R (kA s₀) (deL P).sc 0 200, R (kA s₀) (deL P).sc 200 512, below s₀.sp 48] s.mem w.mem :=
    (ft.mono (by simp)).trans (by rw [kbt.sp] at kw; exact kw.frame)
  obtain fb : ∀ {o l : Nat}, 712 ≤ o → o + l ≤ SV P + 48 →
      bytesAt w.mem (sA (deL P) s₀ o) l = bytesAt s.mem (sA (deL P) s₀ o) l :=
    fun h0 h1 => jt_bytes hp fw h0 h1
  refine ⟨⟨kbw, (kw.cs .x24 (by decide) (by decide)).trans ((kt.gpr _ (by decide)).trans H.x24),
    by rw [fb (by lom) (by lom)]; exact H.rho, by rw [fb (by lom) (by lom)]; exact H.kp,
    by rw [fb (by lom) (by lom)]; exact H.r, by rw [fb (by lom) (by lom)]; exact H.m,
    by rw [show ((jM P).reg s₀).base = sA (deL P) s₀ (CB P - 32) from rfl,
      show (jM P).S.len = 32 + P.ctLen from rfl, fb (by lom) (by lom)]; exact H.msg,
    ?_⟩, dt.of kw.vcs wy, fw⟩
  rw [kbt.x27, show KG.ST = 0 from rfl, ptr_zero] at sw
  rw [sw, ← st]

/-! ## The PRF outputs -/

open VG.Proof.MlKem.AArch64.Noise (rateR Rate128)

/-- After `J(z ‖ c)` and the first `n` PRF outputs in their buffers. -/
structure PT (P : KemLay) (s₀ : State) (n : Nat) (s : State) : Prop where
  kb : KB P (deL P) s₀ s
  x24 : s.gpr .x24 = 1
  d : DOk P s₀ s.mem
  prf : ∀ N < n, PrfAt P (deL P) s₀ s.mem s.mem N

/-- **`J(z ‖ c)` to `JB`**, from the third state, the first `n` PRF outputs kept. -/
theorem tailT_ok {s₀ s : State} (hp : Pre P (deL P) s₀) {n : Nat}
    (hroom : ∀ N < n, JB + 32 ≤ Impl.MlKem.AArch64.Kem16P.bufOff (TP P) N ∧
      Impl.MlKem.AArch64.Kem16P.bufOff (TP P) N + 128 ≤ SV P + 48)
    (H : JT P s₀ (Impl.MlKem.AArch64.Hybrid.blocks (Kem16.jSrc P)) s)
    (hprf : ∀ N < n, PrfAt P (deL P) s₀ s.mem s.mem N) :
    WP isa (.block Impl.MlKem.AArch64.Kem16.tailJ) s (PT P s₀ n) := by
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
    fun t ⟨hB, x24, jb, far, fJ⟩ => ⟨hB.kb, x24.trans H.x24, ⟨?_, ?_, ?_, jb⟩, fun N hN => ?_⟩
  · rw [far (by lom) (by decide)]; exact H.kp
  · rw [far (by lom) (by decide)]; exact H.r
  · rw [far (by lom) (by decide)]; exact H.m
  · show Rate128 _ _ _
    rw [seedState_frame fJ fun r hr => by
      rw [List.mem_singleton.mp hr]; exact sdisj hp (by lom) (by lom) (.inl (by decide))]
    exact rate128_frame (hprf N hN) fJ fun r hr => by
      rw [List.mem_singleton.mp hr]; exact sdisj hp (hroom N hN).2 (by lom) (.inr (hroom N hN).1)

/-! ## `J`'s first blocks with two PRF outputs each, by one call of the three-state permutation -/

section JPrf
open VG.Proof.Sha3.AArch64.Neon (PairAt wordAddr outAddr pairR)
open VG.Proof.Sha3.AArch64.Neon.X2 (callR outN)
open VG.Proof.Sha3.AArch64.Hybrid.X3 (stR)
open VG.Proof.MlKem.AArch64.Hybrid (clobbered)

/-- The pair's states, the call's working space and the three registers kept. -/
abbrev jpR (p : Addr) : Region := ⟨p, 1824⟩

/-- The two buffers, 168 bytes apart. -/
abbrev jdR (D : Addr) : Region := ⟨D, 296⟩

theorem jcov {X : List Region} {p : Addr} {n₀ : Nat} (h : Covers [⟨p, n₀⟩] X) {o n : Nat} (hn : o + n ≤ n₀) :
    Covers [⟨p + BitVec.ofNat 64 o, n⟩] X :=
  (Covers.of_sub fun r hr => by
    rw [List.mem_singleton.mp hr]; exact ⟨⟨p, n₀⟩, List.mem_singleton_self _, o, rfl, hn⟩).trans h

theorem jcov0 {X : List Region} {p : Addr} {n₀ : Nat} (h : Covers [⟨p, n₀⟩] X) {n : Nat} (hn : n ≤ n₀) :
    Covers [⟨p, n⟩] X :=
  (Covers.of_sub fun r hr => by
    rw [List.mem_singleton.mp hr]
    exact ⟨⟨p, n₀⟩, List.mem_singleton_self _, 0, (BitVec.add_zero p).symm, by simpa using hn⟩).trans h

/-- What `jPrfBody` needs of the memory: the pair at `p`, the third state at
`st`, `r` at `R`, the block of `z ‖ c` at `e` and the buffers at `D`. -/
structure JPLay (p st R e D : Addr) (s : State) : Prop where
  cP : Covers [jpR p] s.wr
  cS : Covers [stR st] s.wr
  cD : Covers [jdR D] s.wr
  rR : Covers [⟨R, 32⟩] (s.rd ++ s.wr)
  rE : Covers [⟨e, 136⟩] (s.rd ++ s.wr)
  dPS : (jpR p).Disjoint (stR st)
  dPD : (jpR p).Disjoint (jdR D)
  dPR : (jpR p).Disjoint ⟨R, 32⟩
  dPE : (jpR p).Disjoint ⟨e, 136⟩
  dSD : (stR st).Disjoint (jdR D)
  dSE : (stR st).Disjoint ⟨e, 136⟩
  fP : (Hybrid.frame s.sp).Disjoint (jpR p)
  fS : (Hybrid.frame s.sp).Disjoint (stR st)
  fD : (Hybrid.frame s.sp).Disjoint (jdR D)
  sp : 128 ≤ s.sp.toNat

theorem JPLay.frame {p st R e D : Addr} {s t : State} (h : JPLay p st R e D s) (hr : t.rd = s.rd)
    (hw : t.wr = s.wr) (hsp : t.sp = s.sp) : JPLay p st R e D t := by
  refine ⟨?_, ?_, ?_, ?_, ?_, h.dPS, h.dPD, h.dPR, h.dPE, h.dSD, h.dSE, ?_, ?_, ?_, ?_⟩ <;>
    simp only [hr, hw, hsp]
  exacts [h.cP, h.cS, h.cD, h.rR, h.rE, h.fP, h.fS, h.fD, h.sp]

/-- The registers `jPrfBody` keeps in the pair's working space. -/
def JSaves (p : Addr) (s : State) (m : Mem) : Prop :=
  m.readW (p + BitVec.ofNat 64 1800) 64 = s.gpr .x19 ∧ m.readW (p + BitVec.ofNat 64 1808) 64 = s.gpr .x20 ∧
    m.readW (p + BitVec.ofNat 64 1816) 64 = s.gpr .x21

theorem JSaves.frame {p : Addr} {s : State} {m m' : Mem} (h : JSaves p s m) {rs : List Region}
    (hf : Frame rs m m') (hd : ∀ r ∈ rs, (Region.mk (p + BitVec.ofNat 64 1800) 24).Disjoint r) :
    JSaves p s m' := by
  have c : ∀ k < 3, (Region.mk (p + BitVec.ofNat 64 1800) 24).Contains (p + BitVec.ofNat 64 (1800 + 8 * k)) 8 :=
    fun k hk => by
      rw [show p + BitVec.ofNat 64 (1800 + 8 * k) = p + BitVec.ofNat 64 1800 + BitVec.ofNat 64 (8 * k) by
        rw [ptr_add]]
      exact Offset.contains_base _ (by omega_using [hk]) (by omega_using [hk])
  exact ⟨by rw [← h.1]; exact hf.readW (c 0 (by decide)) hd (by decide),
    by rw [← h.2.1]; exact hf.readW (c 1 (by decide)) hd (by decide),
    by rw [← h.2.2]; exact hf.readW (c 2 (by decide)) hd (by decide)⟩

/-- The set-up: the registers kept, the pointers, and the pair's two states set
to the padded blocks of `PRF₂(r, N)` and `PRF₂(r, N + 1)`. -/
theorem jpInit_ok {s : State} {p st R e D : Addr} {N : Nat}
    (h0 : s.gpr .x0 = p) (h1 : s.gpr .x1 = R) (h2 : s.gpr .x2 = BitVec.ofNat 64 (N + 0x1f00))
    (h3 : s.gpr .x3 = e) (h4 : s.gpr .x4 = D) (hl : JPLay p st R e D s) :
    WP isa (.block (([.str .x .x19 .x0 1800, .str .x .x20 .x0 1808, .str .x .x21 .x0 1816,
        Impl.MlKem.AArch64.mov .x19 .x0, .addImm .x .x20 .x4 0, .addImm .x .x21 .x4 168] : List Instr) ++
      (List.range 25).flatMap (Impl.MlKem.AArch64.Kem16P.prfWordBy .x1 0 (Impl.MlKem.AArch64.mov .x9 .x2) .x19
        (fun w => 0 + 16 * w)) ++
      (List.range 25).flatMap (Impl.MlKem.AArch64.Kem16P.prfWordBy .x1 0 (.addImm .x .x9 .x2 1) .x19
        (fun w => 8 + 16 * w)) ++
      ([Impl.MlKem.AArch64.mov .x1 .x3] : List Instr))) s fun u =>
      Keep [.x1, .x9, .x19, .x20, .x21] s u ∧ u.gpr .x19 = p ∧ u.gpr .x20 = D ∧
      u.gpr .x21 = D + BitVec.ofNat 64 168 ∧ u.gpr .x1 = e ∧
      Frame [jpR p] s.mem u.mem ∧ JSaves p s u.mem ∧
      PairAt u.mem p (Noise.seedState s.mem R N) (Noise.seedState s.mem R (N + 1)) := by
  obtain cs : ∀ k < 3, InRegions s.wr (p + BitVec.ofNat 64 (1800 + 8 * k)) 8 := fun k hk =>
    Hybrid.covers_in hl.cP (by omega_using [hk]) (by decide)
  obtain sv : ∀ k < 3, (jpR p).Contains (p + BitVec.ofNat 64 (1800 + 8 * k)) 8 := fun k hk =>
    Offset.contains_base _ (by omega_using [hk]) (by omega_using [hk])
  rw [WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine wp_strx (a := p + BitVec.ofNat 64 (1800 + 8 * 0)) ⟨by decide, by decide⟩ (by rw [h0]) (cs 0 (by decide))
    fun s₁ m₁ => wp_strx (a := p + BitVec.ofNat 64 (1800 + 8 * 1)) ⟨by decide, by decide⟩
      (by rw [m₁.gpr, h0]) (by rw [m₁.wr]; exact cs 1 (by decide))
    fun s₂ m₂ => wp_strx (a := p + BitVec.ofNat 64 (1800 + 8 * 2)) ⟨by decide, by decide⟩
      (by rw [m₂.gpr, m₁.gpr, h0]) (by rw [m₂.wr, m₁.wr]; exact cs 2 (by decide))
    fun s₃ m₃ => wp_mov fun s₄ o₄ e₄ => wp_addImm (by decide) fun s₅ o₅ e₅ =>
      wp_addImm (by decide) fun s₆ o₆ e₆ => wp_nil ?_
  obtain k6 : Keep [.x19, .x20, .x21] s s₆ :=
    ((((m₁.keep.trans m₂.keep).trans m₃.keep).trans o₄.keep).trans (o₅.keep.trans o₆.keep)).mono (by decide)
  obtain mm : s₆.mem = ((s.mem.writeW (p + BitVec.ofNat 64 (1800 + 8 * 0)) (s.gpr .x19)).writeW
      (p + BitVec.ofNat 64 (1800 + 8 * 1)) (s.gpr .x20)).writeW (p + BitVec.ofNat 64 (1800 + 8 * 2)) (s.gpr .x21) := by
    rw [o₆.mem, o₅.mem, o₄.mem, m₃.mem, m₂.gpr, m₂.mem, m₁.gpr, m₁.mem]
  obtain f6 : Frame [jpR p] s.mem s₆.mem := by
    rw [mm]
    exact (((Frame.refl _ _).writeW (List.mem_singleton_self _) _ (sv 0 (by decide))).writeW
      (List.mem_singleton_self _) _ (sv 1 (by decide))).writeW (List.mem_singleton_self _) _ (sv 2 (by decide))
  obtain sv6 : JSaves p s s₆.mem := by
    rw [mm]
    simp only [Nat.reduceMul, Nat.reduceAdd]
    refine ⟨?_, ?_, ?_⟩
    · rw [Mem.readW_writeW_sep (sep_off p (.inl (by decide)) (by decide) (by decide)) (by decide),
        Mem.readW_writeW_sep (sep_off p (.inl (by decide)) (by decide) (by decide)) (by decide)]
      exact Mem.readW_writeW_self64 _ _ _
    · rw [Mem.readW_writeW_sep (sep_off p (.inl (by decide)) (by decide) (by decide)) (by decide)]
      exact Mem.readW_writeW_self64 _ _ _
    · exact Mem.readW_writeW_self64 _ _ _
  obtain p6 : s₆.gpr .x19 = p := by rw [o₆.gpr _ (by decide), o₅.gpr _ (by decide), e₄, m₃.gpr, m₂.gpr, m₁.gpr, h0]
  obtain d6 : s₆.gpr .x20 = D := by rw [o₆.gpr _ (by decide), e₅, BitVec.add_zero, o₄.gpr _ (by decide), m₃.gpr, m₂.gpr, m₁.gpr, h4]
  obtain d6' : s₆.gpr .x21 = D + BitVec.ofNat 64 168 := by
    rw [e₆, o₅.gpr _ (by decide), o₄.gpr _ (by decide), m₃.gpr, m₂.gpr, m₁.gpr, h4]
  obtain r6 : s₆.gpr .x1 + BitVec.ofNat 64 0 = R := by rw [BitVec.add_zero, k6.get .x1, h1]
  obtain c6 : Covers [pairR p] s₆.wr := by rw [k6.wr]; exact jcov0 hl.cP (by decide)
  obtain dPR : (pairR p).Disjoint ⟨R, 32⟩ := hl.dPR.sub_left (Region.sub_prefix (by decide : 400 ≤ 1824))
  obtain rin : Covers [⟨R, 32⟩] (s₆.rd ++ s₆.wr) := by rw [k6.rd, k6.wr]; exact hl.rR
  obtain hA : ∀ k < 25, (pairR p).Contains (p + BitVec.ofNat 64 (0 + 16 * k)) 8 := fun k hk =>
    Offset.contains_base _ (by omega_using [hk]) (by omega_using [hk])
  obtain hB : ∀ k < 25, (pairR p).Contains (p + BitVec.ofNat 64 (8 + 16 * k)) 8 := fun k hk =>
    Offset.contains_base _ (by omega_using [hk]) (by omega_using [hk])
  refine WP.mono (prfWordsBy_ok (rb := .x1) (N := N) (o := 0) (st := 16) (sd := 0) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p6 r6
    (fun Q is u ku k => wp_mov fun u' hu e => k u' hu (by rw [e, ku.get .x2, k6.get .x2, h2])) hA c6 dPR rin)
    fun u ⟨ku, fu, wu, ou⟩ => ?_
  obtain seedU : ∀ M, Noise.seedState u.mem R M = Noise.seedState s₆.mem R M := fun M =>
    seedState_frame fu fun r hr => by rw [List.mem_singleton.mp hr]; exact dPR.symm
  obtain seed6 : ∀ M, Noise.seedState s₆.mem R M = Noise.seedState s.mem R M := fun M =>
    seedState_frame f6 fun r hr => by rw [List.mem_singleton.mp hr]; exact hl.dPR.symm
  refine WP.mono (prfWordsBy_ok (rb := .x1) (N := N + 1) (o := 8) (st := 16) (sd := 0) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ((ku.get .x19).trans p6)
    (by rw [ku.get .x1]; exact r6)
    (fun Q is v kv k => wp_addImm (by decide) fun v' hv e => k v' hv (by
      rw [e, kv.get .x2, ku.get .x2, k6.get .x2, h2, ← BitVec.ofNat_add, Nat.add_right_comm]))
    hB (by rw [ku.wr]; exact c6) dPR (by rw [ku.rd, ku.wr]; exact rin))
    fun v ⟨kv, fv, wv, ov⟩ => ?_
  refine wp_mov fun w ow ew => wp_nil ?_
  obtain sP : Region.Sub (pairR p) (jpR p) := Region.sub_prefix (by decide : 400 ≤ 1824)
  obtain fsw : Frame [jpR p] s.mem w.mem := by
    rw [ow.mem]
    exact f6.trans ((fu.trans fv).sub fun r hr => ⟨jpR p, List.mem_singleton_self _, by
      rw [List.mem_singleton.mp hr]; exact sP⟩)
  obtain kw : Keep [.x1, .x9, .x19, .x20, .x21] s w :=
    (((k6.trans ku).trans kv).trans ow.keep).mono (by decide)
  obtain svw : JSaves p s w.mem := by
    rw [ow.mem]
    refine sv6.frame (fu.trans fv) fun r hr => ?_
    rw [List.mem_singleton.mp hr]; exact Offset.disjoint_base p (by decide) (by decide)
  refine ⟨kw, (ow.gpr .x19 (by decide)).trans ((kv.get .x19).trans ((ku.get .x19).trans p6)),
    (ow.gpr .x20 (by decide)).trans ((kv.get .x20).trans ((ku.get .x20).trans d6)),
    (ow.gpr .x21 (by decide)).trans ((kv.get .x21).trans ((ku.get .x21).trans d6')),
    ew.trans ((kv.get .x3).trans ((ku.get .x3).trans ((k6.get .x3).trans h3))), fsw, svw, fun i hi => ?_⟩
  rw [ow.mem, read16_dwords]
  have hlo : v.mem.readW (wordAddr p i) 64 = (Noise.seedState s.mem R N)[i]! := by
    have e0 : v.mem.readW (wordAddr p i) 64 = u.mem.readW (wordAddr p i) 64 :=
      ov _ fun j hj => sep_off p (by
        rcases Nat.lt_or_ge j i with h | h
        · exact .inr (by omega_using [h])
        · exact .inl (by omega_using [h])) (by omega_using [hi]) (by omega_using [hj])
    rw [e0, show wordAddr p i = p + BitVec.ofNat 64 (0 + 16 * i) by rw [Nat.zero_add]; rfl, wu i hi, pw, seed6]
  have hhi : v.mem.readW (wordAddr p i + BitVec.ofNat 64 8) 64 = (Noise.seedState s.mem R (N + 1))[i]! := by
    rw [show wordAddr p i + BitVec.ofNat 64 8 = p + BitVec.ofNat 64 (8 + 16 * i) by
      rw [wordAddr, ptr_add, Nat.add_comm], wv i hi, pw, seedU, seed6]
  rw [hlo, hhi]

theorem jsub_call (p : Addr) : Region.Sub (callR (p + 1536)) (jpR p) := Offset.sub_base p (d := 1536) (n := 136) (by decide)
theorem jsave_pair (p : Addr) : (Region.mk (p + BitVec.ofNat 64 1800) 24).Disjoint (pairR p) :=
  Offset.disjoint_base p (by decide) (by decide)
theorem jsave_call (p : Addr) : (Region.mk (p + BitVec.ofNat 64 1800) 24).Disjoint (callR (p + 1536)) :=
  Offset.disjoint p (.inr (by decide)) (by decide) (by decide)
theorem jsave_sub (p : Addr) : Region.Sub (Region.mk (p + BitVec.ofNat 64 1800) 24) (jpR p) :=
  Offset.sub_base p (by decide)
theorem jpair_call (p : Addr) : (pairR p).Disjoint (callR (p + 1536)) := Offset.base_disjoint p (by decide) (by decide)
theorem jout_a (D : Addr) : Region.Sub (outN D 16) (jdR D) := Region.sub_prefix (by decide : 128 ≤ 296)
theorem jout_b (D : Addr) : Region.Sub (outN (D + BitVec.ofNat 64 168) 16) (jdR D) := Offset.sub_base D (by decide)
theorem jout_ab (D : Addr) : (outN D 16).Disjoint (outN (D + BitVec.ofNat 64 168) 16) :=
  Offset.base_disjoint D (by decide) (by decide)

/-- The block at `e` into the third state, by the shared function. -/
theorem jpAbs_ok {u : State} {p st e : Addr} (u19 : u.gpr .x19 = p) (u1 : u.gpr .x1 = e)
    (u28 : u.gpr .x27 = st) (cC : Covers [callR (p + 1536)] u.wr) (cS : Covers [stR st] u.wr)
    (rE : Covers [⟨e, 136⟩] (u.rd ++ u.wr)) (dSE : (stR st).Disjoint ⟨e, 136⟩)
    (dSC : (stR st).Disjoint (callR (p + 1536))) (dCE : (callR (p + 1536)).Disjoint ⟨e, 136⟩) :
    WP isa (Impl.MlKem.AArch64.Paired.linked "vg_mlkem_absorb_136"
      (.block (Impl.MlKem.AArch64.Hybrid.absorbWords .x1 0 17))) u fun v =>
      Keep (([.x9, .x10] : List Reg) ++ ([.x16, .x17] : List Reg)) u v ∧ Frame [stR st, callR (p + 1536)] u.mem v.mem ∧
        stateAt v.mem st = VG.Proof.Sha3.xorAt (stateAt u.mem st) 0 (bytesAt u.mem e 136) := by
  refine Paired.linked_ok (rs := [.x9, .x10]) (P := fun v =>
      Frame [stR st, callR (p + 1536)] u.mem v.mem ∧
        stateAt v.mem st = VG.Proof.Sha3.xorAt (stateAt u.mem st) 0 (bytesAt u.mem e 136)) u19
      (cC _ _ ⟨_, List.mem_singleton_self _, Paired.linkSlot_contains p⟩) (by decide) (by decide)
      (fun _ _ _ mv h => by rw [mv]; exact h) fun t kt mt _ => ?_
  obtain fs : Frame [callR (p + 1536)] u.mem t.mem := by
    rw [mt]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Paired.linkSlot_contains p)
  refine WP.mono (absorbWords_ok (r := .x1) (e := e) (st := st) (eo := 0) (n := 17) (by decide)
    ((kt.get .x1).trans u1) ((kt.get .x27).trans u28) (by decide) (by decide) (by decide)
    (fun w hw' => by
      rw [kt.rd, kt.wr]
      exact covers_in rE (by omega_using [hw']) (by decide))
    (by rw [kt.wr]; exact cS) (by rw [ptr_zero]; exact dSE)) fun w ⟨kw, fw, sw⟩ => ?_
  refine ⟨kw, fw.readW (r := callR (p + 1536)) (Paired.linkSlot_contains p) (by
    intro r hr; rw [List.mem_singleton.mp hr]; exact dSC.symm) (by decide),
    (fs.mono (by simp)).trans (fw.mono (by simp)), ?_⟩
  rw [sw, ptr_zero, VG.Proof.Sha3.AArch64.Hybrid.X3.stateAt_frame fs (fun r hr => by
    rw [List.mem_singleton.mp hr]; exact dSC), show 8 * 17 = 136 from rfl,
    VG.Proof.MlKem.bytesAt_frame fs (fun r hr => by rw [List.mem_singleton.mp hr]; exact dCE.symm) (by decide)]

/-- **`jPrfBody`**: `PRF₂(r, N)` and `PRF₂(r, N + 1)` to the buffers at `D`
and `D + 168`, and the block at `e` absorbed into the third state, permuted. -/
theorem jPrfBody_ok {sha3 : Bool} {s : State} {p st R e D : Addr} {N : Nat}
    (h0 : s.gpr .x0 = p) (h1 : s.gpr .x1 = R) (h2 : s.gpr .x2 = BitVec.ofNat 64 (N + 0x1f00))
    (h3 : s.gpr .x3 = e) (h4 : s.gpr .x4 = D) (h28 : s.gpr .x27 = st) (hl : JPLay p st R e D s) :
    WP isa (Impl.MlKem.AArch64.Kem16P.jPrfBody sha3) s fun t =>
      Keep clobbered s t ∧
      Frame [jpR p, stR st, jdR D, Hybrid.frame s.sp] s.mem t.mem ∧
      Rate128 t.mem D (keccakF (Noise.seedState s.mem R N)) ∧
      Rate128 t.mem (D + BitVec.ofNat 64 168) (keccakF (Noise.seedState s.mem R (N + 1))) ∧
      stateAt t.mem st = keccakF (VG.Proof.Sha3.xorAt (stateAt s.mem st) 0 (bytesAt s.mem e 136)) := by
  unfold Impl.MlKem.AArch64.Kem16P.jPrfBody
  obtain dSC : (stR st).Disjoint (callR (p + 1536)) := (hl.dPS.sub_left (jsub_call p)).symm
  obtain dCE : (callR (p + 1536)).Disjoint ⟨e, 136⟩ := hl.dPE.sub_left (jsub_call p)
  obtain dPS : (pairR p).Disjoint (stR st) := hl.dPS.sub_left (Region.sub_prefix (by decide : 400 ≤ 1824))
  obtain cC : Covers [callR (p + 1536)] s.wr := jcov hl.cP (o := 1536) (n := 136) (by decide)
  obtain cPr : Covers [pairR p] s.wr := jcov0 hl.cP (by decide)
  refine WP.seq (WP.mono (jpInit_ok h0 h1 h2 h3 h4 hl) fun u ⟨ku, u19, u20, u21, u1, fu, su, pu⟩ => ?_)
  obtain stU : stateAt u.mem st = stateAt s.mem st :=
    VG.Proof.Sha3.AArch64.Hybrid.X3.stateAt_frame fu fun r hr => by
      rw [List.mem_singleton.mp hr]; exact hl.dPS.symm
  obtain eU : bytesAt u.mem e 136 = bytesAt s.mem e 136 :=
    VG.Proof.MlKem.bytesAt_frame fu (fun r hr => by rw [List.mem_singleton.mp hr]; exact hl.dPE.symm) (by decide)
  -- the block of `z ‖ c` into the third state, by the shared function
  refine WP.seq (WP.mono (jpAbs_ok u19 u1 ((ku.get .x27).trans h28) (by rw [ku.wr]; exact cC)
    (by rw [ku.wr]; exact hl.cS) (by rw [ku.rd, ku.wr]; exact hl.rE) hl.dSE dSC dCE) fun v ⟨kv, fv, sv⟩ => ?_)
  rw [stU, eU] at sv
  -- the three states permuted together
  obtain kuv := ku.trans kv
  obtain pv : PairAt v.mem p (Noise.seedState s.mem R N) (Noise.seedState s.mem R (N + 1)) :=
    VG.Proof.Sha3.AArch64.Hybrid.X3.pairAt_frame pu fv fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl; exact dPS; exact jpair_call p
  refine WP.seq (WP.mono (Hybrid.x3call_ok (sha3 := sha3) (q := p + 1536)
    (S := VG.Proof.Sha3.xorAt (stateAt s.mem st) 0 (bytesAt s.mem e 136))
    ((kv.get .x19).trans u19) rfl (by rw [kuv.get .x27, h28]) pv sv dPS (jpair_call p) dSC
    (by rw [kuv.sp]; exact hl.fP.sub_right (jsub_call p))
    (by rw [kuv.wr]; exact Covers.cons cPr (Covers.cons hl.cS (Covers.cons cC Covers.nil)))
    (by rw [kuv.sp]; exact hl.sp) (by rw [kuv.sp]; exact hl.fP.sub_right (Region.sub_prefix (by decide)))
    (by rw [kuv.sp]; exact hl.fS))
    fun w ⟨kw, fw, pw', sw⟩ => ?_)
  rw [kuv.sp] at fw
  obtain kuw := kuv.trans kw
  -- the first 128 bytes of each state to its buffer
  change WP isa (.block (_ ++ _)) w _
  rw [WP.block_append_iff]
  refine WP.mono (VG.Proof.Sha3.AArch64.Neon.X2.squeeze_ok (n := 16) (by decide) (rp := .x19) (ra := .x20) (rb := .x21)
    ((kw.get .x19).trans ((kv.get .x19).trans u19)) ((kw.get .x20).trans ((kv.get .x20).trans u20))
    ((kw.get .x21).trans ((kv.get .x21).trans u21)) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) pw' (jout_ab D) (hl.dPD.sub_left (Region.sub_prefix (by decide : 400 ≤ 1824)) |>.sub_right (jout_a D))
    (hl.dPD.sub_left (Region.sub_prefix (by decide : 400 ≤ 1824)) |>.sub_right (jout_b D))
    (fun i hi => by
      rw [kuw.rd, kuw.wr]
      exact covers_in (Covers.right hl.cP) (off := 16 * i) (by omega_using [hi]) (by decide))
    (fun i hi => by
      rw [kuw.wr]
      exact covers_in hl.cD (off := 8 * i) (by omega_using [hi]) (by decide))
    (fun i hi => by
      rw [kuw.wr, show outAddr (D + BitVec.ofNat 64 168) i = D + BitVec.ofNat 64 (168 + 8 * i) by
        rw [outAddr, ptr_add]]
      exact covers_in hl.cD (by omega_using [hi]) (by decide))) fun y ⟨ky, fy, ay, by'⟩ => ?_
  -- the registers kept in the pair's working space
  obtain saves : JSaves p s y.mem := by
    refine ((su.frame fv fun r hr => ?_).frame fw fun r hr => ?_).frame fy fun r hr => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (hl.dPS.sub_left (jsave_sub p))
      · exact jsave_call p
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact jsave_pair p
      · exact hl.dPS.sub_left (jsave_sub p)
      · exact jsave_call p
      · exact (hl.fP.sub_right (jsave_sub p)).symm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (hl.dPD.sub_left (jsave_sub p)).sub_right (jout_a D)
      · exact (hl.dPD.sub_left (jsave_sub p)).sub_right (jout_b D)
  obtain y19 : y.gpr .x19 = p := by rw [ky.gpr _ (by decide) (by decide), kw.get .x19, kv.get .x19, u19]
  obtain cSv : ∀ k < 3, InRegions (y.rd ++ y.wr) (p + BitVec.ofNat 64 (1800 + 8 * k)) 8 := fun k hk => by
    rw [ky.rd, ky.wr, kuw.rd, kuw.wr]
    exact covers_in (Covers.right hl.cP) (by omega_using [hk]) (by decide)
  refine wp_ldrx ⟨by decide, by decide⟩ (by rw [y19]) (cSv 2 (by decide)) fun y₁ o₁ e₁ =>
    wp_ldrx ⟨by decide, by decide⟩ (by rw [o₁.gpr _ (by decide), y19]) (by rw [o₁.rd, o₁.wr]; exact cSv 1 (by decide))
      fun y₂ o₂ e₂ => wp_ldrx ⟨by decide, by decide⟩ (by rw [o₂.gpr _ (by decide), o₁.gpr _ (by decide), y19])
        (by rw [o₂.rd, o₂.wr, o₁.rd, o₁.wr]; exact cSv 0 (by decide)) fun y₃ o₃ e₃ => wp_nil ?_
  obtain m3 : y₃.mem = y.mem := o₃.mem.trans (o₂.mem.trans o₁.mem)
  refine ⟨⟨fun r hr => ?_, o₃.rd.trans (o₂.rd.trans (o₁.rd.trans (ky.rd.trans kuw.rd))),
    o₃.wr.trans (o₂.wr.trans (o₁.wr.trans (ky.wr.trans kuw.wr))),
    o₃.sp.trans (o₂.sp.trans (o₁.sp.trans (ky.sp.trans kuw.sp))), fun r hr => ?_⟩, ?_, ?_, ?_, ?_⟩
  · by_cases a19 : r = .x19
    · subst a19; rw [e₃, o₂.mem, o₁.mem]; exact saves.1
    by_cases a20 : r = .x20
    · subst a20; rw [o₃.gpr _ (by decide), e₂, o₁.mem]; exact saves.2.1
    by_cases a21 : r = .x21
    · subst a21; rw [o₃.gpr _ (by decide), o₂.gpr _ (by decide), e₁]; exact saves.2.2
    rw [o₃.gpr _ (by simpa using a19), o₂.gpr _ (by simpa using a20), o₁.gpr _ (by simpa using a21),
      ky.gpr r (fun h => hr (by subst h; decide)) (fun h => hr (by subst h; decide)), kw.gpr r hr,
      (kv.mono (rs' := clobbered) (by decide)).gpr r hr,
      ku.gpr r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun h => hr (by subst h; decide), fun h => hr (by subst h; decide), a19, a20, a21⟩)]
  · exact (((o₁.keep.trans o₂.keep).trans o₃.keep).vcs r hr).trans (by rw [ky.vec]; exact kuw.vcs r hr)
  · rw [m3]
    refine (((fu.mono (by simp)).trans (fv.sub fun r hr => ?_)).trans (fw.sub fun r hr => ?_)).trans
      (fy.sub fun r hr => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨stR st, by simp, fun a h => h⟩
      · exact ⟨jpR p, by simp, jsub_call p⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact ⟨jpR p, by simp, Region.sub_prefix (by decide : 400 ≤ 1824)⟩
      · exact ⟨stR st, by simp, fun a h => h⟩
      · exact ⟨jpR p, by simp, jsub_call p⟩
      · exact ⟨Hybrid.frame s.sp, by simp, fun a h => h⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨jdR D, by simp, jout_a D⟩
      · exact ⟨jdR D, by simp, jout_b D⟩
  · intro i hi; rw [m3]; exact ay i hi
  · intro i hi; rw [m3]; exact by' i hi
  · rw [m3, VG.Proof.Sha3.AArch64.Hybrid.X3.stateAt_frame fy (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hl.dSD.sub_right (jout_a D)
      · exact hl.dSD.sub_right (jout_b D)), sw]

/-- A call of code that keeps `x30`, from its execution. -/
theorem wp_call_clob {name : String} {c : Prog isa} {s : State} {Q : State → Prop}
    (h : WP isa c s.callEntry fun u => Keep clobbered s.callEntry u ∧ Q u) :
    WP isa (.call name c) s fun u => Keep clobbered s.callEntry u ∧ Q u := by
  obtain ⟨t, u, e, q⟩ := h
  have ret : isa.ret s.callEntry u = some u := by
    simp only [isa, VG.AArch64.ret, q.1.get .x30, ite_true]
  exact ⟨_, u, Exec.call (call_callEntry s) e ret, q⟩

/-! ### Timing -/

open VG.Proof.AesGcm.AArch64 (Eq2 TT rel_seq rel_taint)

/-- A call of code inline leaks what the code does from its entry. -/
theorem callBody_relCT {n : String} {c : Prog isa} {σ₁ σ₂ : State}
    (h : RelCT isa (Eq2 σ₁.callEntry σ₂.callEntry) c TT) : RelCT isa (Eq2 σ₁ σ₂) (.call n c) TT := by
  intro x y tx ty x' y' hp ex ey
  obtain ⟨rfl, rfl⟩ := hp
  cases ex with
  | call hx bx _ =>
    cases ey with
    | call hy b' _ =>
      rw [call_callEntry, Option.some.injEq] at hx hy
      subst hx hy
      obtain ⟨ht, -⟩ := h _ _ _ _ _ _ ⟨rfl, rfl⟩ bx b'
      exact ⟨by rw [ht], trivial⟩

/-- **`jPrfBody` leaks only its public pointers**: the set-up and the
absorption by the taint analysis, the call by `Hybrid.x3call_relCT`, and the
squeeze by the taint analysis from `x19`, `x20` and `x21`. -/
theorem jPrfBody_relCT {sha3 : Bool} {σ₁ σ₂ : State} {p st R e D : Addr} {N : Nat}
    (h0₁ : σ₁.gpr .x0 = p) (h1₁ : σ₁.gpr .x1 = R) (h2₁ : σ₁.gpr .x2 = BitVec.ofNat 64 (N + 0x1f00))
    (h3₁ : σ₁.gpr .x3 = e) (h4₁ : σ₁.gpr .x4 = D) (h28₁ : σ₁.gpr .x27 = st) (hl₁ : JPLay p st R e D σ₁)
    (h0₂ : σ₂.gpr .x0 = p) (h1₂ : σ₂.gpr .x1 = R) (h2₂ : σ₂.gpr .x2 = BitVec.ofNat 64 (N + 0x1f00))
    (h3₂ : σ₂.gpr .x3 = e) (h4₂ : σ₂.gpr .x4 = D) (h28₂ : σ₂.gpr .x27 = st) (hl₂ : JPLay p st R e D σ₂)
    (sp : σ₁.sp = σ₂.sp) :
    RelCT isa (Eq2 σ₁ σ₂) (Impl.MlKem.AArch64.Kem16P.jPrfBody sha3) TT := by
  unfold Impl.MlKem.AArch64.Kem16P.jPrfBody
  obtain dSC : (stR st).Disjoint (callR (p + 1536)) := (hl₁.dPS.sub_left (jsub_call p)).symm
  obtain dCE : (callR (p + 1536)).Disjoint ⟨e, 136⟩ := hl₁.dPE.sub_left (jsub_call p)
  obtain dPS : (pairR p).Disjoint (stR st) := hl₁.dPS.sub_left (Region.sub_prefix (by decide : 400 ≤ 1824))
  refine rel_seq (rel_taint [.x0, .x1, .x2, .x3, .x4] sp (by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · rw [h0₁, h0₂]
      · rw [h1₁, h1₂]
      · rw [h2₁, h2₂]
      · rw [h3₁, h3₂]
      · rw [h4₁, h4₂]) ⟨_, by taint_decide⟩)
    (jpInit_ok h0₁ h1₁ h2₁ h3₁ h4₁ hl₁) (jpInit_ok h0₂ h1₂ h2₂ h3₂ h4₂ hl₂)
    fun u₁ u₂ ⟨ku₁, u19₁, u20₁, u21₁, u1₁, fu₁, _, pu₁⟩ ⟨ku₂, u19₂, u20₂, u21₂, u1₂, fu₂, _, pu₂⟩ => ?_
  refine rel_seq (rel_taint [.x1, .x19, .x27] (by rw [ku₁.sp, ku₂.sp, sp]) (by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · rw [u1₁, u1₂]
      · rw [u19₁, u19₂]
      · rw [ku₁.get .x27, ku₂.get .x27, h28₁, h28₂]) ⟨_, by taint_decide⟩)
    (jpAbs_ok u19₁ u1₁ ((ku₁.get .x27).trans h28₁) (by rw [ku₁.wr]; exact jcov hl₁.cP (o := 1536) (n := 136) (by decide))
      (by rw [ku₁.wr]; exact hl₁.cS) (by rw [ku₁.rd, ku₁.wr]; exact hl₁.rE) hl₁.dSE dSC dCE)
    (jpAbs_ok u19₂ u1₂ ((ku₂.get .x27).trans h28₂) (by rw [ku₂.wr]; exact jcov hl₂.cP (o := 1536) (n := 136) (by decide))
      (by rw [ku₂.wr]; exact hl₂.cS) (by rw [ku₂.rd, ku₂.wr]; exact hl₂.rE) hl₂.dSE dSC dCE)
    fun v₁ v₂ ⟨kv₁, fv₁, _⟩ ⟨kv₂, fv₂, _⟩ => ?_
  obtain kuv₁ := ku₁.trans kv₁
  obtain kuv₂ := ku₂.trans kv₂
  obtain pd : ∀ r ∈ [stR st, callR (p + 1536)], (pairR p).Disjoint r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl; exact dPS; exact jpair_call p
  obtain pv₁ := VG.Proof.Sha3.AArch64.Hybrid.X3.pairAt_frame pu₁ fv₁ pd
  obtain pv₂ := VG.Proof.Sha3.AArch64.Hybrid.X3.pairAt_frame pu₂ fv₂ pd
  obtain c₁ : Hybrid.CallLay p (p + 1536) st v₁ := ⟨rfl, dPS, jpair_call p, dSC,
    (by rw [kuv₁.sp]; exact hl₁.fP.sub_right (jsub_call p)),
    (by rw [kuv₁.wr]; exact Covers.cons (jcov0 hl₁.cP (by decide))
          (Covers.cons hl₁.cS (Covers.cons (jcov hl₁.cP (o := 1536) (n := 136) (by decide)) Covers.nil))),
    (by rw [kuv₁.sp]; exact hl₁.sp),
    (by rw [kuv₁.sp]; exact hl₁.fP.sub_right (Region.sub_prefix (by decide : 400 ≤ 1824))),
    (by rw [kuv₁.sp]; exact hl₁.fS)⟩
  obtain c₂ : Hybrid.CallLay p (p + 1536) st v₂ := ⟨rfl, dPS, jpair_call p, dSC,
    (by rw [kuv₂.sp]; exact hl₂.fP.sub_right (jsub_call p)),
    (by rw [kuv₂.wr]; exact Covers.cons (jcov0 hl₂.cP (by decide))
          (Covers.cons hl₂.cS (Covers.cons (jcov hl₂.cP (o := 1536) (n := 136) (by decide)) Covers.nil))),
    (by rw [kuv₂.sp]; exact hl₂.sp),
    (by rw [kuv₂.sp]; exact hl₂.fP.sub_right (Region.sub_prefix (by decide : 400 ≤ 1824))),
    (by rw [kuv₂.sp]; exact hl₂.fS)⟩
  obtain v19₁ : v₁.gpr .x19 = p := (kv₁.get .x19).trans u19₁
  obtain v19₂ : v₂.gpr .x19 = p := (kv₂.get .x19).trans u19₂
  obtain v28₁ : v₁.gpr .x27 = st := by rw [kuv₁.get .x27, h28₁]
  obtain v28₂ : v₂.gpr .x27 = st := by rw [kuv₂.get .x27, h28₂]
  refine rel_seq (Hybrid.x3call_relCT (sha3 := sha3) c₁ c₂ v19₁ v19₂ v28₁ v28₂ (by rw [kuv₁.sp, kuv₂.sp, sp]))
    (Hybrid.x3call_ok (sha3 := sha3) (S := stateAt v₁.mem st) v19₁ rfl v28₁ pv₁ rfl c₁.d01 c₁.d02 c₁.d12 c₁.f2 c₁.cov
      c₁.sp c₁.f0 c₁.f1)
    (Hybrid.x3call_ok (sha3 := sha3) (S := stateAt v₂.mem st) v19₂ rfl v28₂ pv₂ rfl c₂.d01 c₂.d02 c₂.d12 c₂.f2 c₂.cov
      c₂.sp c₂.f0 c₂.f1)
    fun w₁ w₂ ⟨kw₁, _⟩ ⟨kw₂, _⟩ => ?_
  exact rel_taint [.x19, .x20, .x21] (by rw [kw₁.sp, kw₂.sp, kuv₁.sp, kuv₂.sp, sp]) (by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · rw [kw₁.get .x19, kw₂.get .x19, v19₁, v19₂]
      · rw [kw₁.get .x20, kw₂.get .x20, kv₁.get .x20, kv₂.get .x20, u20₁, u20₂]
      · rw [kw₁.get .x21, kw₂.get .x21, kv₁.get .x21, kv₂.get .x21, u21₁, u21₂])
    ⟨_, by taint_decide⟩

end JPrf

section JPrfKem
open VG.Proof.Sha3.AArch64.Neon (PairAt wordAddr outAddr pairR)
open VG.Proof.Sha3.AArch64.Hybrid.X3 (stR)
open VG.Proof.MlKem.AArch64.Hybrid (clobbered)

/-- What `jPrf` writes. -/
abbrev jpW (P : KemLay) (s₀ : State) (b : Nat) : List Region :=
  [jpR (sA (deL P) s₀ SS), stR (kA s₀ (deL P).sc),
    jdR (sA (deL P) s₀ (Impl.MlKem.AArch64.Kem16P.bufOff (TP P) (2 * b))), Hybrid.frame s₀.sp]

/-- A region of `scratch` apart from what `jPrf` writes. -/
theorem jpW_far {s₀ : State} (hp : Pre P (deL P) s₀) (hk : Stk128 P (deL P) s₀) {b o l : Nat}
    (hbuf : Impl.MlKem.AArch64.Kem16P.bufOff (TP P) (2 * b) + 296 ≤ SV P) (h0 : 200 ≤ o)
    (h1 : o + l ≤ SV P + 48)
    (h2 : o + l ≤ SS ∨ (SS + 1824 ≤ o ∧ o + l ≤ Impl.MlKem.AArch64.Kem16P.bufOff (TP P) (2 * b)) ∨
      Impl.MlKem.AArch64.Kem16P.bufOff (TP P) (2 * b) + 296 ≤ o) :
    ∀ r ∈ jpW P s₀ b, (R (kA s₀) (deL P).sc o l).Disjoint r := by
  have hw := hp.wf
  obtain tp : SS + 1824 ≤ TP P := by lom
  obtain bf : Impl.MlKem.AArch64.Kem16P.bufOff (TP P) (2 * b) = TP P + 168 * (2 * b) := rfl
  intro r hr
  simp only [jpW, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact sdisj hp h1 (o₂ := SS) (l₂ := 1824) (by lom)
      (by rcases h2 with h | ⟨h, _⟩ | h
          · exact .inl h
          · exact .inr h
          · exact .inr (by omega_using [h, tp, bf]))
  · rw [stR_sc]; exact sdisj hp h1 (by lom) (.inr h0)
  · exact sdisj hp h1 (o₂ := Impl.MlKem.AArch64.Kem16P.bufOff (TP P) (2 * b)) (l₂ := 296) (by omega_using [hbuf])
      (by rcases h2 with h | ⟨_, h⟩ | h
          · exact .inl (by omega_using [h, tp, bf])
          · exact .inl h
          · exact .inr h)
  · exact (hk.R hp.scb (hp.fs h1)).symm

/-- `jPrfBody`'s arguments for block `b`. -/
theorem jArgs_ok {s₀ s : State} (kb : KB P (deL P) s₀ s) {b : Nat} (hN : 2 * b + 0x1f00 < 65536)
    (hbo : Impl.MlKem.AArch64.Kem16P.bufOff (TP P) (2 * b) < 65536) (heo : CB P - 32 + 136 * b < 65536) :
    WP isa (.block (Impl.MlKem.AArch64.Kem16P.jArgs P b)) s fun u =>
      Only [.x0, .x1, .x2, .x3, .x4] s u ∧ u.gpr .x0 = sA (deL P) s₀ SS ∧ u.gpr .x1 = sA (deL P) s₀ RB ∧
        u.gpr .x2 = BitVec.ofNat 64 (2 * b + 0x1f00) ∧ u.gpr .x3 = sA (deL P) s₀ (CB P - 32 + 136 * b) ∧
        u.gpr .x4 = sA (deL P) s₀ (Impl.MlKem.AArch64.Kem16P.bufOff (TP P) (2 * b)) := by
  simp only [Impl.MlKem.AArch64.Kem16P.jArgs, List.append_assoc, List.cons_append, List.nil_append]
  exact wp_ptrTo (by decide) (by decide) fun a₁ o₁ e₁ => wp_ptrTo (by decide) (by decide) fun a₂ o₂ e₂ =>
    wp_movz fun a₃ o₃ e₃ => wp_ptrTo (by decide) heo fun a₄ o₄ e₄ => wp_ptrTo' (by decide) hbo fun u o₅ e₅ =>
      ⟨(((o₁.trans o₂).trans o₃).trans o₄).trans o₅,
        by rw [o₅.get .x0, o₄.get .x0, o₃.get .x0, o₂.get .x0, e₁, kb.x27],
        by rw [o₅.get .x1, o₄.get .x1, o₃.get .x1, e₂, o₁.get .x27, kb.x27],
        by rw [o₅.get .x2, o₄.get .x2, e₃]; exact imm16_eq hN,
        by rw [o₅.get .x3, e₄, o₃.get .x27, o₂.get .x27, o₁.get .x27, kb.x27],
        by rw [e₅, o₄.get .x27, o₃.get .x27, o₂.get .x27, o₁.get .x27, kb.x27]⟩

/-- What `jPrfBody` needs of the memory, at the call. -/
theorem jpLay_of {s₀ u : State} (hp : Pre P (deL P) s₀) (hk : Stk128 P (deL P) s₀) {b : Nat}
    (hb : 136 * b + 136 ≤ 32 + P.ctLen) (hbuf' : Impl.MlKem.AArch64.Kem16P.bufOff (TP P) (2 * b) + 296 ≤ SV P) (kbu : KB P (deL P) s₀ u) :
    JPLay (sA (deL P) s₀ SS) (kA s₀ (deL P).sc) (sA (deL P) s₀ RB) (sA (deL P) s₀ (CB P - 32 + 136 * b))
      (sA (deL P) s₀ (Impl.MlKem.AArch64.Kem16P.bufOff (TP P) (2 * b))) u.callEntry := by
  have hw := hp.wf
  obtain bf : ∀ N, Impl.MlKem.AArch64.Kem16P.bufOff (TP P) N = TP P + 168 * N := fun _ => rfl
  obtain tp : SS + 1824 ≤ TP P := by lom
  obtain fr : ∀ {o l : Nat}, o + l ≤ SV P + 48 →
      (Hybrid.frame u.callEntry.sp).Disjoint (R (kA s₀) (deL P).sc o l) := fun h => by
    rw [State.callEntry_sp, kbu.sp]; exact hk.R hp.scb (hp.fs h)
  exact ⟨cov_s hp kbu (by lom), by rw [stR_sc]; exact cov_s hp kbu (by lom),
    cov_s hp kbu (by omega_using [hbuf']), cov_sr hp kbu (by lom), cov_sr hp kbu (by lom),
    by rw [stR_sc]; exact sdisj hp (by lom) (by lom) (.inr (by lom)),
    sdisj hp (by lom) (by omega_using [hbuf']) (.inl (by omega_using [tp, bf (2 * b), hbuf'])),
    sdisj hp (by lom) (by lom) (.inr (by lom)),
    sdisj hp (by lom) (by lom) (.inl (by lom)),
    by rw [stR_sc]; exact sdisj hp (by lom) (by omega_using [hbuf']) (.inl (by omega_using [tp, bf (2 * b), hbuf'])),
    by rw [stR_sc]; exact sdisj hp (by lom) (by lom) (.inl (by lom)),
    fr (by lom), by rw [stR_sc]; exact fr (by lom), fr (by omega_using [hbuf']),
    by rw [State.callEntry_sp, kbu.sp]; exact hk.sp⟩

/-- **Block `b` of `z ‖ c` and `PRF₂(r, 2b)`, `PRF₂(r, 2b + 1)`**, by one call of `jPrfBody`. -/
theorem jPrf_ok {sha3 : Bool} (v : Proof.Sha3.AArch64.Permutation) {s₀ s : State} (hp : Pre P (deL P) s₀)
    (hk : Stk128 P (deL P) s₀) {b : Nat} (hb : 136 * b + 136 ≤ 32 + P.ctLen)
    (hN : 2 * b + 0x1f00 < 65536)
    (hbuf : Impl.MlKem.AArch64.Kem16P.bufOff (TP P) (2 * b) + 296 ≤ CB P - 32)
    (hbo : Impl.MlKem.AArch64.Kem16P.bufOff (TP P) (2 * b) < 65536)
    (heo : CB P - 32 + 136 * b < 65536)
    (H : JT P s₀ b s) (hprf : ∀ N < 2 * b, PrfAt P (deL P) s₀ s.mem s.mem N)
    (hd : Proof.Sha3.AArch64.D8 v.callee.name s) :
    WP isa (Impl.MlKem.AArch64.Kem16P.jPrf sha3 P b) s fun w =>
      JT P s₀ (b + 1) w ∧ (∀ N < 2 * b + 2, PrfAt P (deL P) s₀ w.mem w.mem N) ∧
        Proof.Sha3.AArch64.D8 v.callee.name w := by
  have hw := hp.wf
  have kb := H.kb
  obtain bf : ∀ N, Impl.MlKem.AArch64.Kem16P.bufOff (TP P) N = TP P + 168 * N := fun _ => rfl
  obtain tp : SS + 1824 ≤ TP P := by lom
  obtain cbs : CB P - 32 + (32 + P.ctLen) ≤ SV P := by lom
  obtain hbuf' : Impl.MlKem.AArch64.Kem16P.bufOff (TP P) (2 * b) + 296 ≤ SV P := by omega_using [hbuf, cbs]
  unfold Impl.MlKem.AArch64.Kem16P.jPrf
  refine WP.seq (WP.mono_syms (jArgs_ok kb hN hbo heo) fun u ⟨ku, u0, u1, u2, u3, u4⟩ uy => ?_)
  obtain kbu := kb.block ku.keep ku.mem (by decide)
  have kl : Keep linkRegs u u.callEntry :=
    ⟨fun r hr => State.callEntry_gpr u hr, rfl, rfl, rfl, fun _ _ => rfl⟩
  have hl := jpLay_of hp hk hb hbuf' kbu
  refine WP.mono_syms (wp_call_clob (jPrfBody_ok (sha3 := sha3) (N := 2 * b) ((kl.get .x0).trans u0)
    ((kl.get .x1).trans u1) ((kl.get .x2).trans u2) ((kl.get .x3).trans u3) ((kl.get .x4).trans u4)
    ((kl.get .x27).trans kbu.x27) hl)) fun w ⟨kw, fw, ra, rb, sw⟩ wy => ?_
  rw [State.callEntry_mem, State.callEntry_sp, kbu.sp] at fw
  rw [State.callEntry_mem, ku.mem] at ra rb sw
  obtain kuw : Keep (linkRegs ++ clobbered) u w := kl.trans kw
  obtain kbw := kbu.frame kuw fw (by decide) fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact safe_scr hp (by lom)
    · rw [stR_sc]; exact safe_scr hp (by lom)
    · exact safe_scr hp hbuf'
    · exact Hybrid.safe_frame hp hk
  obtain fs : Frame (jpW P s₀ b) s.mem w.mem := by rw [← ku.mem]; exact fw
  obtain fb : ∀ {o l : Nat}, 200 ≤ o → o + l ≤ SV P + 48 →
      (o + l ≤ SS ∨ (SS + 1824 ≤ o ∧ o + l ≤ Impl.MlKem.AArch64.Kem16P.bufOff (TP P) (2 * b)) ∨
        Impl.MlKem.AArch64.Kem16P.bufOff (TP P) (2 * b) + 296 ≤ o) →
      bytesAt w.mem (sA (deL P) s₀ o) l = bytesAt s.mem (sA (deL P) s₀ o) l := fun h0 h1 h2 =>
    VG.Proof.MlKem.bytesAt_frame fs (jpW_far hp hk hbuf' h0 h1 h2) (by lom)
  obtain seed : ∀ M, Noise.seedState w.mem (sA (deL P) s₀ RB) M = Noise.seedState s.mem (sA (deL P) s₀ RB) M :=
    fun M => seedState_frame fs (jpW_far hp hk hbuf' (by decide) (by lom) (.inl (by decide)))
  have hm := H.msg
  rw [show ((jM P).reg s₀).base = sA (deL P) s₀ (CB P - 32) from rfl,
    show (jM P).S.len = 32 + P.ctLen from rfl] at hm
  have hlen : (jE P s₀).length = 32 + P.ctLen := by rw [← hm]; exact VG.Proof.MlKem.bytesAt_length _ _ _
  refine ⟨⟨kbw, (kw.gpr .x24 (by decide)).trans ((kl.get .x24).trans ((ku.get .x24).trans H.x24)),
    by rw [fb (by lom) (by lom) (.inl (by lom))]; exact H.rho,
    by rw [fb (by lom) (by lom) (.inl (by lom))]; exact H.kp,
    by rw [fb (by lom) (by lom) (.inl (by lom))]; exact H.r,
    by rw [fb (by lom) (by lom) (.inl (by lom))]; exact H.m,
    by rw [show ((jM P).reg s₀).base = sA (deL P) s₀ (CB P - 32) from rfl,
      show (jM P).S.len = 32 + P.ctLen from rfl, fb (by lom) (by lom) (.inr (.inr (by omega_using [hbuf])))]
       exact hm, ?_⟩, fun N hN => ?_, hd.of (fun r hr => (kuw.vcs r hr).trans (ku.vcs r hr)) (wy.trans uy)⟩
  · rw [sw, H.hash, show sA (deL P) s₀ (CB P - 32 + 136 * b) = sA (deL P) s₀ (CB P - 32) + BitVec.ofNat 64 (136 * b)
      from (ptr_add _ _ _).symm, ← VG.Proof.MlKem.bytesAt_slice _ _ (by omega_using [hb]), hm]
    exact hstate_full (by omega_using [hlen, hb])
  · show Rate128 _ _ _
    rw [seed N]
    rcases (by omega_using [hN] : N < 2 * b ∨ N = 2 * b ∨ N = 2 * b + 1) with hN | rfl | rfl
    · exact rate128_frame (hprf N hN) fs (jpW_far hp hk hbuf' (by omega_using [bf N, tp])
        (by omega_using [bf N, bf (2 * b), hbuf', hN])
        (.inr (.inl ⟨by omega_using [bf N, tp], by omega_using [bf N, bf (2 * b), hN]⟩)))
    · exact ra
    · rw [show Impl.MlKem.AArch64.Kem16P.bufOff (TP P) (2 * b + 1) =
        Impl.MlKem.AArch64.Kem16P.bufOff (TP P) (2 * b) + 168 by rw [bf, bf]; omega_using [],
        show sA (deL P) s₀ (Impl.MlKem.AArch64.Kem16P.bufOff (TP P) (2 * b) + 168) =
          sA (deL P) s₀ (Impl.MlKem.AArch64.Kem16P.bufOff (TP P) (2 * b)) + BitVec.ofNat 64 168 from
          (ptr_add _ _ _).symm]
      exact rb

/-- **The first blocks of `z ‖ c` and the first `2n` PRF outputs**, two at a time. -/
theorem jPrfs_ok {sha3 : Bool} (v : Proof.Sha3.AArch64.Permutation) {s₀ s : State} (hp : Pre P (deL P) s₀)
    (hk : Stk128 P (deL P) s₀) {n : Nat} (hn : 1 ≤ n)
    (hroom : ∀ b < n, 136 * b + 136 ≤ 32 + P.ctLen ∧ 2 * b + 0x1f00 < 65536 ∧
      Impl.MlKem.AArch64.Kem16P.bufOff (TP P) (2 * b) + 296 ≤ CB P - 32 ∧
      Impl.MlKem.AArch64.Kem16P.bufOff (TP P) (2 * b) < 65536 ∧ CB P - 32 + 136 * b < 65536)
    (H : JT P s₀ 0 s) (hd : Proof.Sha3.AArch64.D8 v.callee.name s) :
    WP isa (Impl.MlKem.AArch64.seqs ((List.range n).map (Impl.MlKem.AArch64.Kem16P.jPrf sha3 P))) s
      fun w => JT P s₀ n w ∧ (∀ N < 2 * n, PrfAt P (deL P) s₀ w.mem w.mem N) ∧
        Proof.Sha3.AArch64.D8 v.callee.name w :=
  WPs.seqs (map_range_ne_nil hn _)
    (WPs.range (I := fun b w => JT P s₀ b w ∧ (∀ N < 2 * b, PrfAt P (deL P) s₀ w.mem w.mem N) ∧
        Proof.Sha3.AArch64.D8 v.callee.name w)
      (fun b hb _ ⟨Hw, pw, dw⟩ => WP.mono (jPrf_ok (sha3 := sha3) v hp hk (hroom b hb).1 (hroom b hb).2.1
        (hroom b hb).2.2.1 (hroom b hb).2.2.2.1 (hroom b hb).2.2.2.2 Hw pw dw)
        fun w ⟨Jw, pw', dw'⟩ => ⟨Jw, fun N hN => pw' N (by omega_using [hN]), dw'⟩)
      ⟨H, fun _ h => absurd h (Nat.not_lt_zero _), hd⟩)

/-! ### Timing -/

open VG.Proof.AesGcm.AArch64 (Eq2 TT rel_seq rel_taint)

/-- **One call of `jPrfBody` leaks only public pointers**, in two runs with
`scratch` at the same address. -/
theorem jPrf_relCT {sha3 : Bool} {s₀ u₀ w₁ w₂ : State} (hp₁ : Pre P (deL P) s₀) (hk₁ : Stk128 P (deL P) s₀)
    (hp₂ : Pre P (deL P) u₀) (hk₂ : Stk128 P (deL P) u₀) (hsc : kA s₀ (deL P).sc = kA u₀ (deL P).sc)
    (hsp : s₀.sp = u₀.sp) {b : Nat} (hb : 136 * b + 136 ≤ 32 + P.ctLen) (hN : 2 * b + 0x1f00 < 65536)
    (hbuf : Impl.MlKem.AArch64.Kem16P.bufOff (TP P) (2 * b) + 296 ≤ CB P - 32)
    (hbo : Impl.MlKem.AArch64.Kem16P.bufOff (TP P) (2 * b) < 65536) (heo : CB P - 32 + 136 * b < 65536)
    (hset : ∃ h, (taint.check (Taint.ofRegs [.x27]) (.block (Impl.MlKem.AArch64.Kem16P.jArgs P b)) h).isSome = true)
    (k₁ : KB P (deL P) s₀ w₁) (k₂ : KB P (deL P) u₀ w₂) :
    RelCT isa (Eq2 w₁ w₂) (Impl.MlKem.AArch64.Kem16P.jPrf sha3 P b) TT := by
  have hw := hp₁.wf
  obtain cbs : CB P - 32 + (32 + P.ctLen) ≤ SV P := by lom
  obtain hbuf' : Impl.MlKem.AArch64.Kem16P.bufOff (TP P) (2 * b) + 296 ≤ SV P := by omega_using [hbuf, cbs]
  obtain hsA : ∀ o, sA (deL P) u₀ o = sA (deL P) s₀ o := fun o => by
    show kA u₀ _ + _ = kA s₀ _ + _
    rw [hsc]
  unfold Impl.MlKem.AArch64.Kem16P.jPrf
  refine rel_seq (rel_taint [.x27] (by rw [k₁.sp, k₂.sp, hsp]) (by
      intro r hr; rw [List.mem_singleton.mp hr, k₁.x27, k₂.x27]; exact hsc) hset)
    (jArgs_ok k₁ hN hbo heo) (jArgs_ok k₂ hN hbo heo)
    fun u₁ u₂ ⟨ku₁, a0₁, a1₁, a2₁, a3₁, a4₁⟩ ⟨ku₂, a0₂, a1₂, a2₂, a3₂, a4₂⟩ => ?_
  obtain kb₁ := k₁.block ku₁.keep ku₁.mem (by decide)
  obtain kb₂ := k₂.block ku₂.keep ku₂.mem (by decide)
  have hl₁ := jpLay_of hp₁ hk₁ hb hbuf' kb₁
  have hl₂ := jpLay_of hp₂ hk₂ hb hbuf' kb₂
  rw [hsA, hsA, hsA, hsA, ← hsc] at hl₂
  have kl : ∀ u : State, Keep linkRegs u u.callEntry := fun u =>
    ⟨fun r hr => State.callEntry_gpr u hr, rfl, rfl, rfl, fun _ _ => rfl⟩
  exact callBody_relCT (jPrfBody_relCT (N := 2 * b)
    (((kl u₁).get .x0).trans a0₁) (((kl u₁).get .x1).trans a1₁) (((kl u₁).get .x2).trans a2₁)
    (((kl u₁).get .x3).trans a3₁) (((kl u₁).get .x4).trans a4₁) (((kl u₁).get .x27).trans kb₁.x27) hl₁
    (((kl u₂).get .x0).trans (a0₂.trans (hsA _))) (((kl u₂).get .x1).trans (a1₂.trans (hsA _)))
    (((kl u₂).get .x2).trans a2₂) (((kl u₂).get .x3).trans (a3₂.trans (hsA _)))
    (((kl u₂).get .x4).trans (a4₂.trans (hsA _))) (((kl u₂).get .x27).trans (kb₂.x27.trans hsc.symm)) hl₂
    (by rw [State.callEntry_sp, State.callEntry_sp, kb₁.sp, kb₂.sp, hsp]))

theorem seqs_cons_ne {a : Prog isa} {l : List (Prog isa)} (h : l ≠ []) :
    Impl.MlKem.AArch64.seqs (a :: l) = .seq a (Impl.MlKem.AArch64.seqs l) := by
  cases l with
  | nil => exact absurd rfl h
  | cons => rfl

/-- **The calls of `jPrfBody` leak only public pointers.** -/
theorem jPrfs_relCT {sha3 : Bool} (v : Proof.Sha3.AArch64.Permutation) {s₀ u₀ : State}
    (hp₁ : Pre P (deL P) s₀) (hk₁ : Stk128 P (deL P) s₀) (hp₂ : Pre P (deL P) u₀) (hk₂ : Stk128 P (deL P) u₀)
    (hsc : kA s₀ (deL P).sc = kA u₀ (deL P).sc) (hsp : s₀.sp = u₀.sp) {n : Nat}
    (hroom : ∀ b < n, 136 * b + 136 ≤ 32 + P.ctLen ∧ 2 * b + 0x1f00 < 65536 ∧
      Impl.MlKem.AArch64.Kem16P.bufOff (TP P) (2 * b) + 296 ≤ CB P - 32 ∧
      Impl.MlKem.AArch64.Kem16P.bufOff (TP P) (2 * b) < 65536 ∧ CB P - 32 + 136 * b < 65536)
    (hset : ∀ b < n, ∃ h, (taint.check (Taint.ofRegs [.x27])
      (.block (Impl.MlKem.AArch64.Kem16P.jArgs P b)) h).isSome = true) {m : Nat} :
    ∀ {j : Nat}, 1 ≤ m → j + m ≤ n → ∀ {w₁ w₂ : State}, JT P s₀ j w₁ →
      (∀ N < 2 * j, PrfAt P (deL P) s₀ w₁.mem w₁.mem N) → Proof.Sha3.AArch64.D8 v.callee.name w₁ →
      JT P u₀ j w₂ → (∀ N < 2 * j, PrfAt P (deL P) u₀ w₂.mem w₂.mem N) → Proof.Sha3.AArch64.D8 v.callee.name w₂ →
      RelCT isa (Eq2 w₁ w₂) (Impl.MlKem.AArch64.seqs ((List.range' j m).map (Impl.MlKem.AArch64.Kem16P.jPrf sha3 P)))
        TT := by
  induction m with
  | zero => intro j h; exact absurd h (by decide)
  | succ m ih =>
    intro j _ hjm w₁ w₂ H₁ p₁ d₁ H₂ p₂ d₂
    have hb := hroom j (by omega_using [hjm])
    have r := jPrf_relCT (sha3 := sha3) hp₁ hk₁ hp₂ hk₂ hsc hsp hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2
      (hset j (by omega_using [hjm])) H₁.kb H₂.kb
    rw [List.range'_succ, List.map_cons]
    cases m with
    | zero => exact r
    | succ m =>
      rw [seqs_cons_ne (by simp [List.range'_succ])]
      exact rel_seq r (jPrf_ok v hp₁ hk₁ hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2 H₁ p₁ d₁)
        (jPrf_ok v hp₂ hk₂ hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2 H₂ p₂ d₂)
        fun x₁ x₂ ⟨J₁, q₁, e₁⟩ ⟨J₂, q₂, e₂⟩ =>
          ih (j := j + 1) (by omega_using []) (by omega_using [hjm]) J₁ (fun N hN => q₁ N (by omega_using [hN])) e₁
            J₂ (fun N hN => q₂ N (by omega_using [hN])) e₂

/-- **The rest of `J(z ‖ c)`**, from block `j`, the first `n` PRF outputs kept. -/
theorem jTopFrom_ok (v : Proof.Sha3.AArch64.Permutation) {s₀ s : State} (hp : Pre P (deL P) s₀)
    (hk : Stk128 P (deL P) s₀) (hs : SrcOk (Kem16.jSrc P)) (ho : Hybrid.HashOk P (Kem16.jSrc P))
    {j n : Nat} (hj : j < Impl.MlKem.AArch64.Hybrid.blocks (Kem16.jSrc P))
    (hroom : ∀ N < n, 712 ≤ Impl.MlKem.AArch64.Kem16P.bufOff (TP P) N ∧
      Impl.MlKem.AArch64.Kem16P.bufOff (TP P) N + 128 ≤ SV P + 48)
    (H : JT P s₀ j s) (hprf : ∀ N < n, PrfAt P (deL P) s₀ s.mem s.mem N)
    (hd : Proof.Sha3.AArch64.D8 v.callee.name s) :
    WP isa (Impl.MlKem.AArch64.Kem16P.jTopFrom v.callee P j) s fun w =>
      JT P s₀ (Impl.MlKem.AArch64.Hybrid.blocks (Kem16.jSrc P)) w ∧
        (∀ N < n, PrfAt P (deL P) s₀ w.mem w.mem N) ∧ Proof.Sha3.AArch64.D8 v.callee.name w := by
  have hw := hp.wf
  have hpart := ho.part
  obtain far : ∀ {o l : Nat}, 712 ≤ o → o + l ≤ SV P + 48 →
      ∀ r ∈ [R (kA s₀) (deL P).sc 0 200, R (kA s₀) (deL P).sc 200 512, below s₀.sp 48], (R (kA s₀) (deL P).sc o l).Disjoint r :=
    fun h0 h1 r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact sdisj hp h1 (by lom) (.inr (by omega_using [h0]))
      · exact sdisj hp h1 (by lom) (.inr (by omega_using [h0]))
      · exact below_R hp hp.scb (hp.fs h1)
  unfold Impl.MlKem.AArch64.Kem16P.jTopFrom
  refine WP.mono (WPs.seqs (map_range_ne_nil (by omega_using [hj]) _)
    (WPs.range (I := fun i w => JT P s₀ (j + i) w ∧ (∀ N < n, PrfAt P (deL P) s₀ w.mem w.mem N) ∧
        Proof.Sha3.AArch64.D8 v.callee.name w)
      (fun i hi _ ⟨Hw, pw, dw⟩ => WP.mono (jStep v hp hk hs (by
        simp only [Impl.MlKem.AArch64.Hybrid.blocks] at hj hi; omega_using [hi, hpart]) Hw dw)
        fun w ⟨Jw, dw', fw⟩ => ⟨Jw, fun N hN => ?_, dw'⟩) ⟨H, hprf, hd⟩)) fun w ⟨Jw, pw, dw⟩ =>
    ⟨by rw [Nat.add_sub_cancel' (Nat.le_of_lt hj)] at Jw; exact Jw, pw, dw⟩
  show Rate128 _ _ _
  rw [seedState_frame fw (far (by decide) (by lom))]
  exact rate128_frame (pw N hN) fw (far (hroom N hN).1 (hroom N hN).2)

end JPrfKem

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

/-- The first phase and `z ‖ c` copied to `scratch`, with no block of it absorbed. -/
theorem prefixM_ok (hash : FixedHash.HashFn) (v : Proof.Sha3.AArch64.Permutation)
    (hG : FixedHash.HashCorrect hash v.callee.name .x27 KEM.ST KEM.WK 72 6
      [⟨.x27,KEM.MB,32⟩,⟨.x25,768*P.k+32,32⟩] [⟨.x27,KEM.KP,32⟩,⟨.x27,KEM.RB,32⟩])
    {s₀ : State} (hp : Pre P (deL P) s₀) (hc : Calls P) (h8 : 8 * (P.ctLen / 8) = P.ctLen)
    (tables : Optimized.Tables s₀)
    (depthA : (Impl.MlKem.AArch64.FixedHashDecaps.deStartUsing hash P).aarch64Depth ≤ 3)
    (h8d : Proof.Sha3.AArch64.D8 v.callee.name s₀) :
    WP isa (.seq (Impl.MlKem.AArch64.FixedHashDecaps.deStartUsing hash P)
      (.block (Impl.MlKem.AArch64.Kem16.startJ P))) s₀ fun t =>
      JT P s₀ 0 t ∧ Proof.Sha3.AArch64.D8 v.callee.name t := by
  have hw := hp.wf
  have scratch0 : Covers [⟨kA s₀ (deL P).sc,P.scl⟩] s₀.wr := by
    have hh := cov_w₀ hp (b:=(deL P).sc) (o:=0) (l:=P.scl) ⟨hp.scw,hp.scb⟩
      (by rw [hp.scl]; omega_using [])
    simpa only [R,ptr_zero] using hh
  refine WP.seq (WP.mono_syms (Optimized.WP.tablesDepth (start_using_ok hash hG hp hc tables.transforms
    tables.gamma tables.gammaRead (Optimized.apart_of_covers tables.gammaApart scratch0) h8d) tables depthA)
    fun uA ⟨hA, ta⟩ syA => ?_)
  exact WP.mono_syms (Optimized.WP.tablesDepth (Hybrid.startJ_ok hp h8 hA) ta (Nat.zero_le _))
    fun sJ ⟨hJ, _⟩ syJ => ⟨⟨hJ.a.kb, hJ.a.x24, hJ.a.rho, hJ.a.kp, hJ.a.r, hJ.a.m, hJ.msg,
      by rw [Hybrid.hstate_zero]; exact hJ.zero⟩, h8d.of hJ.a.kb.vcs (syJ.trans syA)⟩

/-- `Â` after the key: entry `(i, j)` at `tE P s₀ (k i + j)`. -/
abbrev dkM (P : KemLay) (s₀ : State) : MatLoc := ⟨fun i j => tE P s₀ (P.k * i + j), tlR P s₀⟩

theorem matOk_key {s₀ s : State} (hp : Pre P (deL P) s₀) (ht : TailPre P s₀) (hk : KB P (deL P) s₀ s) :
    MatOk true P (deL P) s₀ 3 (CB P) (dkM P s₀) := by
  have hw := hp.wf
  refine ⟨fun i hi j hj => tE_sub (ij_lt hi hj), fun i hi j hj => ?_, .inr ⟨?_, ht.wr⟩⟩
  · refine Covers.left (Covers.of_sub fun r hr => ?_)
    rw [List.mem_singleton.mp hr]
    have := mul_succ_le (a := 512) (ij_lt hi hj)
    exact ⟨_, ht.rd, P.dkLen + 512 * (P.k * i + j), rfl, by
      show P.dkLen + 512 * (P.k * i + j) + 512 ≤ P.dkLen + (512 * (P.k * P.k) + 8); omega_using [this]⟩
  · exact readonly_enc hp hk (encArgs hw) (by rw [hk.wr]; exact ht.wr)
      (by rw [hk.sp]; exact ht.stk.sub_right (below_sub (by decide) (by decide)))

/-- The re-encryption reads `Â` after the key from `ek`, which it keeps in `x19`. -/
theorem matBase_key {s₀ : State} (hp : Pre P (deL P) s₀) :
    MatBase P (deL P) (atX19 s₀ (kA s₀ ((deL P).slot 0) + BitVec.ofNat 64 (384 * P.k))) (dkM P s₀) .key := by
  have hw := hp.wf
  have hf := hw.facts
  refine ⟨by decide, fun i hi j hj => ?_, fun s hk i hi j hj => ?_⟩
  · have := mul_succ_le (a := 512) (ij_lt hi hj)
    show 384 * P.k + 96 + 512 * (P.k * i + j) < 65536
    omega_using [this, hf]
  · show s.gpr .x19 + BitVec.ofNat 64 (384 * P.k + 96 + 512 * (P.k * i + j)) =
      kA s₀ 0 + BitVec.ofNat 64 (768 * P.k + 96 + 512 * (P.k * i + j))
    rw [hk.cs .x19 (by decide) (by decide), atX19_x19, ptr_add,
      show 384 * P.k + (384 * P.k + 96 + 512 * (P.k * i + j)) = 768 * P.k + 96 + 512 * (P.k * i + j) by omega]
    rfl

/-- The decapsulation with `Â` from after the key, up to the load of the key's pointer, and the rest:
`decapsMat_correct`. -/
theorem decapsMat_correct' (sha3 : Bool) (hash : FixedHash.HashFn) (v : Proof.Sha3.AArch64.Permutation)
    (valid : PrfValidW P (deL P) prf v.callee.name)
    (hG : FixedHash.HashCorrect hash v.callee.name .x27 KEM.ST KEM.WK 72 6
      [⟨.x27,KEM.MB,32⟩,⟨.x25,768*P.k+32,32⟩] [⟨.x27,KEM.KP,32⟩,⟨.x27,KEM.RB,32⟩])
    {s₀ : State} (hp : Pre P (deL P) s₀) (hk : Stk128 P (deL P) s₀)
    (hs : SrcOk (Impl.MlKem.AArch64.Kem16.jSrc P))
    (ho : HashOk P (Impl.MlKem.AArch64.Kem16.jSrc P)) (h8 : 8 * (P.ctLen / 8) = P.ctLen)
    (hr : Noise.Room P) (hc : Calls P) (tables : Optimized.Tables s₀) (ts : TStk s₀)
    (ht : TailPre P s₀) {a : Nat → Nat → Poly}
    (ha : ∀ e < P.k * P.k, PolyIsW 16 s₀.mem (tE P s₀ e) (a (e / P.k) (e % P.k)))
    (hk1 : 1 ≤ P.k * P.k)
    (hpl : 2 * P.k ≤ Impl.MlKem.AArch64.Kem16P.placed P
      (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Kem16.jSrc P)))
    (hroom : ∀ N < 2 * ((Impl.MlKem.AArch64.Kem16P.placed P
      (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Kem16.jSrc P)) + 1) / 2),
      N < 256 ∧ Impl.MlKem.AArch64.Kem16P.bufOff (TP P) N + 128 ≤ SV P ∧
      Impl.MlKem.AArch64.Kem16P.bufOff (TP P) N < 65536)
    (depthA : (Impl.MlKem.AArch64.FixedHashDecaps.deStartUsing hash P).aarch64Depth ≤ 3)
    (hjp : ∀ b < (Impl.MlKem.AArch64.Kem16P.placed P
        (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Kem16.jSrc P)) + 1) / 2,
      136 * b + 136 ≤ 32 + P.ctLen ∧ 2 * b + 0x1f00 < 65536 ∧
      Impl.MlKem.AArch64.Kem16P.bufOff (TP P) (2 * b) + 296 ≤ CB P - 32 ∧
      Impl.MlKem.AArch64.Kem16P.bufOff (TP P) (2 * b) < 65536 ∧ CB P - 32 + 136 * b < 65536)
    (hjb : (Impl.MlKem.AArch64.Kem16P.placed P
      (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Kem16.jSrc P)) + 1) / 2 <
        Impl.MlKem.AArch64.Hybrid.blocks (Impl.MlKem.AArch64.Kem16.jSrc P))
    (depthP : (Impl.MlKem.AArch64.seqs ((List.range ((Impl.MlKem.AArch64.Kem16P.placed P
      (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Kem16.jSrc P)) + 1) / 2)).map
        (Impl.MlKem.AArch64.Kem16P.jPrf sha3 P))).aarch64Depth ≤ 8)
    (depthJ : (Impl.MlKem.AArch64.Kem16P.jTopFrom v.callee P ((Impl.MlKem.AArch64.Kem16P.placed P
      (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Kem16.jSrc P)) + 1) / 2)).aarch64Depth ≤ 8)
    (h8d : Proof.Sha3.AArch64.D8 v.callee.name s₀) :
    WPs [Impl.MlKem.AArch64.FixedHashDecaps.deStartUsing hash P, .block (Impl.MlKem.AArch64.Kem16.startJ P),
      Impl.MlKem.AArch64.seqs ((List.range (((Impl.MlKem.AArch64.Kem16P.placed P (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Kem16.jSrc P))) + 1) / 2)).map (Impl.MlKem.AArch64.Kem16P.jPrf sha3 P)),
      Impl.MlKem.AArch64.Kem16P.jTopFrom v.callee P (((Impl.MlKem.AArch64.Kem16P.placed P (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Kem16.jSrc P))) + 1) / 2), .block Impl.MlKem.AArch64.Kem16.tailJ] s₀
      fun u => WP isa (Impl.MlKem.AArch64.Kem16P.encryptRestCall prf P (Impl.MlKem.AArch64.Kem16P.placed P (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Kem16.jSrc P))) .x25 (384 * P.k) .x27 (CB P) .key) u
        fun d => WP isa P.deCmp d fun e => KB P (deL P) s₀ e ∧
          WP isa (.seq (Impl.MlKem.AArch64.keyTo14 P) (.block (deSel ++ P.kemEpilogue))) e fun t =>
            abiPreserved s₀ t ∧ ∃ mB : Mem, (∀ i < P.k, ∀ j < P.k, aMW true (dkM P s₀) mB i j = a i j) ∧
              DoneW P s₀ (dkM P s₀) mB 1 t := by
  have hw := hp.wf
  have scratch0 : Covers [⟨kA s₀ (deL P).sc,P.scl⟩] s₀.wr := by
    have hh := cov_w₀ hp (b:=(deL P).sc) (o:=0) (l:=P.scl) ⟨hp.scw,hp.scb⟩
      (by rw [hp.scl]; omega_using [])
    simpa only [R,ptr_zero] using hh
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
  -- the first blocks of `z ‖ c`, with the PRF outputs
  refine WPs.cons (WP.mono_syms (WP.tail ht (WP.tables128 (jPrfs_ok (sha3 := sha3) v hp hk
    (by
      have k1 : 1 ≤ P.k := Nat.one_le_iff_ne_zero.mpr fun h => by rw [h] at hk1; exact absurd hk1 (by decide)
      omega_using [hpl, k1]) hjp j0 (h8d.of hJ.a.kb.vcs (syJ.trans syA))) tj tsJ depthP) depthP
    hJ.a.kb.wr hJ.a.kb.sp tJ) fun u ⟨⟨⟨hU, pU, dU⟩, tu⟩, tlU⟩ syU => ?_)
  have tsU : TStk u := tsJ.of syU (by rw [hU.kb.sp, hJ.a.kb.sp])
  -- the rest of `J(z ‖ c)`
  refine WPs.cons (WP.mono_syms (WP.tail ht (WP.tables128 (jTopFrom_ok v hp hk hs ho hjb
    (fun N hN => ⟨Nat.le_trans (by lom : 712 ≤ TP P) (Nat.le_add_right _ _),
      by have := (hroom N hN).2.1; omega_using [this]⟩) hU pU dU) tu tsU depthJ)
    depthJ hU.kb.wr hU.kb.sp tlU) fun u' ⟨⟨⟨hU', pU', _⟩, tu'⟩, tlU'⟩ syU' => ?_)
  have tsU' : TStk u' := tsU.of syU' (by rw [hU'.kb.sp, hU.kb.sp])
  -- `J(z ‖ c)` to `JB`
  refine WPs.cons (WP.mono_syms (WP.tail ht (WP.tables128 (tailT_ok hp (n := Impl.MlKem.AArch64.Kem16P.placed P
      (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Kem16.jSrc P)))
    (fun N hN => ⟨Nat.le_trans (by lom : JB + 32 ≤ TP P) (Nat.le_add_right _ _),
      by have := (hroom N (by omega_using [hN])).2.1; omega_using [this]⟩) hU' (fun N hN => pU' N (by omega_using [hN])))
    tu' tsU' (Nat.zero_le _)) (Nat.zero_le _) hU'.kb.wr hU'.kb.sp tlU') fun u₂ ⟨⟨h₂, t₂⟩, tl₂⟩ sy₂ => ?_)
  -- the re-encryption, reading `Â` after the key, the comparison and the selection
  have red : ∀ e < P.k * P.k, PolyIsW 16 u₂.mem (tE P s₀ e) (a (e / P.k) (e % P.k)) := fun e he =>
    polyIsW16_of_bytesAt (ha e he) (tl₂ e he)
  refine WP.mono (fused_c_P_ok' valid hp hr hc hpl (matBase_key hp) t₂.transforms h₂.kb
    (matOk_key hp ht h₂.kb) (fun hi hj => (red _ (ij_lt hi hj)).1) h₂.d t₂.gamma t₂.gammaRead t₂.gammaApart
    t₂.gammaStack (fun N hN => h₂.prf N (Nat.lt_of_lt_of_le hN (Nat.min_le_left _ _)))
    (h8d.of h₂.kb.vcs (sy₂.trans (syU'.trans (syU.trans (syJ.trans syA))))))
    fun _ hd => WP.mono hd fun _ he => ⟨he.1, WP.mono he.2
      fun t ht' => ⟨ht'.abi, u₂.mem, fun i hi j hj => ?_, by rw [h₂.x24] at ht'; exact ht'⟩⟩
  obtain ⟨e1, e2⟩ := ij_div (i := i) hj
  have r := (red _ (ij_lt hi hj)).2
  rw [e1, e2] at r
  exact r

/-- **The decapsulation with `Â` from after the key is correct**: it leaves
`decaps`'s result, re-encrypting with the matrix `a` that `dk` is followed by. -/
theorem decapsMat_correct (sha3 : Bool) (hash : FixedHash.HashFn) (v : Proof.Sha3.AArch64.Permutation)
    (valid : PrfValidW P (deL P) prf v.callee.name)
    (hG : FixedHash.HashCorrect hash v.callee.name .x27 KEM.ST KEM.WK 72 6
      [⟨.x27,KEM.MB,32⟩,⟨.x25,768*P.k+32,32⟩] [⟨.x27,KEM.KP,32⟩,⟨.x27,KEM.RB,32⟩])
    {s₀ : State} (hp : Pre P (deL P) s₀) (hk : Stk128 P (deL P) s₀)
    (hs : SrcOk (Impl.MlKem.AArch64.Kem16.jSrc P))
    (ho : HashOk P (Impl.MlKem.AArch64.Kem16.jSrc P)) (h8 : 8 * (P.ctLen / 8) = P.ctLen)
    (hr : Noise.Room P) (hc : Calls P) (tables : Optimized.Tables s₀) (ts : TStk s₀)
    (ht : TailPre P s₀) {a : Nat → Nat → Poly}
    (ha : ∀ e < P.k * P.k, PolyIsW 16 s₀.mem (tE P s₀ e) (a (e / P.k) (e % P.k)))
    (hk1 : 1 ≤ P.k * P.k)
    (hpl : 2 * P.k ≤ Impl.MlKem.AArch64.Kem16P.placed P
      (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Kem16.jSrc P)))
    (hroom : ∀ N < 2 * ((Impl.MlKem.AArch64.Kem16P.placed P
      (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Kem16.jSrc P)) + 1) / 2),
      N < 256 ∧ Impl.MlKem.AArch64.Kem16P.bufOff (TP P) N + 128 ≤ SV P ∧
      Impl.MlKem.AArch64.Kem16P.bufOff (TP P) N < 65536)
    (depthA : (Impl.MlKem.AArch64.FixedHashDecaps.deStartUsing hash P).aarch64Depth ≤ 3)
    (hjp : ∀ b < (Impl.MlKem.AArch64.Kem16P.placed P
        (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Kem16.jSrc P)) + 1) / 2,
      136 * b + 136 ≤ 32 + P.ctLen ∧ 2 * b + 0x1f00 < 65536 ∧
      Impl.MlKem.AArch64.Kem16P.bufOff (TP P) (2 * b) + 296 ≤ CB P - 32 ∧
      Impl.MlKem.AArch64.Kem16P.bufOff (TP P) (2 * b) < 65536 ∧ CB P - 32 + 136 * b < 65536)
    (hjb : (Impl.MlKem.AArch64.Kem16P.placed P
      (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Kem16.jSrc P)) + 1) / 2 <
        Impl.MlKem.AArch64.Hybrid.blocks (Impl.MlKem.AArch64.Kem16.jSrc P))
    (depthP : (Impl.MlKem.AArch64.seqs ((List.range ((Impl.MlKem.AArch64.Kem16P.placed P
      (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Kem16.jSrc P)) + 1) / 2)).map
        (Impl.MlKem.AArch64.Kem16P.jPrf sha3 P))).aarch64Depth ≤ 8)
    (depthJ : (Impl.MlKem.AArch64.Kem16P.jTopFrom v.callee P ((Impl.MlKem.AArch64.Kem16P.placed P
      (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Kem16.jSrc P)) + 1) / 2)).aarch64Depth ≤ 8)
    (h8d : Proof.Sha3.AArch64.D8 v.callee.name s₀) :
    WP isa (Impl.MlKem.AArch64.Kem16P.decapsMat sha3 hash prf v.callee P) s₀ fun t =>
      abiPreserved s₀ t ∧ ∃ mB : Mem, (∀ i < P.k, ∀ j < P.k, aMW true (dkM P s₀) mB i j = a i j) ∧
        DoneW P s₀ (dkM P s₀) mB 1 t := by
  have h := decapsMat_correct' sha3 hash v valid hG hp hk hs ho h8 hr hc tables ts ht ha hk1 hpl hroom depthA hjp hjb depthP depthJ h8d
  unfold Impl.MlKem.AArch64.Kem16P.decapsMat
  refine WPs.seqs (List.cons_ne_nil _ _) ?_
  exact WP.mono h fun _ h => WP.mono h fun _ h => WP.mono h fun _ h => WP.mono h fun _ h => WP.mono h fun _ h =>
    WP.seq (WP.mono h fun _ h => WP.seq (WP.mono h fun _ h => h.2))

end VG.Proof.MlKem.AArch64.Kem16P

end
