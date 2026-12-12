module

public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.HashTable.Arm
public import VerifiedGarbage.Proof.Rsa.Contract
public import VerifiedGarbage.Proof.Rsa.PreKey
public import VerifiedGarbage.Proof.RsaOaep.Arm.DecCall
public import VerifiedGarbage.Proof.RsaOaep.Arm.DecP
public import VerifiedGarbage.Proof.RsaOaep.Arm.DecVerified
public import VerifiedGarbage.Proof.RsaOaep.Arm.EncEm
public import VerifiedGarbage.Proof.RsaOaep.Arm.MgfSlots
public import VerifiedGarbage.Proof.RsaPkcs1Sig.Arm.Callees
public import VerifiedGarbage.Proof.RsaPss.Arm.CtBase
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.RegUpd
import VerifiedGarbage.Proof.Framework.Arm.Syms
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Mgf1.Bytes
import VerifiedGarbage.Proof.RsaOaep.Arm.Calls
import VerifiedGarbage.Proof.RsaOaep.Arm.LabelT
import VerifiedGarbage.Proof.RsaPkcs1Sig.Arm.Mem
import VerifiedGarbage.Proof.RsaPkcs1Sig.Arm.Vp
import VerifiedGarbage.Proof.RsaPss.Arm.CtSel
import VerifiedGarbage.Proof.RsaPss.Arm.Step
import all Init.Data.Nat.Bitwise.Basic
meta import VerifiedGarbage.Impl.RsaOaep.Arm

/-!
# RSAES-OAEP encryption with a precomputed public key on ARMv7: the call

The arguments of `vg_rsa_public_precomputed_checked` (`pa_vp`): `out`, `pre`,
`e`, `EM` (`k` bytes at `scratch + oEm`) as the input, and the rest of
`scratch` from `oRsa` on; the call (`call_vp`, correct and constant time: its
arguments and the public data it reads are the same in two runs), which
writes the public operation of the masked `EM`, that is the encryption
(`encrypt_some`), to `out`, or zeros.
-/

@[expose] public section

namespace VG.Proof.RsaOaep.Arm.Enc

open VG VG.Arm VG.Impl.RsaOaep.Arm VG.Proof.RsaPkcs1Sig.Arm VG.Proof.RsaPss.Arm VG.Proof.RsaOaep.Arm
open VG.Impl.RsaPss.Arm (sp0 ld st mw atS frameBytes sS oRsa arg copyArg)
open VG.Proof.Rsa.Arm.Recover (VP)
open VG.Proof.RsaPss.Arm.Sg (wl wl_cons wl_nil wl_other wl_read wl_frame rdS)

variable (h g : OHash)

theorem rdArg {L : Lay} (m : Mem) (v : BitVec 32) {d j : Nat} (hd : d + 4 ≤ 64) (hj : j < 18) :
    (m.writeW (L.fr d) v).readW (L.fr (arg j)) 32 = m.readW (L.fr (arg j)) 32 :=
  Lay.readW_fr_other L m v (by unfold arg Impl.RsaPkcs1Sig.Arm.argOff frameBytes; split <;> omega_arith) (by
    unfold arg Impl.RsaPkcs1Sig.Arm.argOff frameBytes; split <;> omega_arith) (by omega_arith)

/-- The call's stack arguments but the first. -/
abbrev outv (P : EP) : List (BitVec 32) :=
  [BitVec.ofNat 32 P.el, P.scr + BitVec.ofNat 32 oEm, BitVec.ofNat 32 P.K, P.scr + BitVec.ofNat 32 oRsa,
    BitVec.ofNat 32 (P.scl - 1024)]

theorem pa_wp (P : EP) {σ s : State} (hc : Ctx (P.lay h.H.D) P.scr σ s) (hi : In h.H.D P σ) :
    WP isa (.block pubArgs) s fun t =>
      t.mem = wl (P.lay h.H.D) (s.mem.writeW (State.addr P.B) P.e) 1 (outv P) ∧
      t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧ t.gpr .r0 = P.out ∧
      t.gpr .r1 = BitVec.ofNat 32 P.K ∧ t.gpr .r2 = P.pre ∧ t.gpr .r3 = BitVec.ofNat 32 P.rl := by
  have hg := hi.geo
  have hs1 := hi.pubScr.2
  obtain ⟨a0, r0, v0⟩ := argAt hi hc.st (j := 0) (by decide)
  obtain ⟨a3, r3, v3⟩ := argAt hi hc.st (j := 3) (by decide)
  obtain ⟨a4, r4, v4⟩ := argAt hi hc.st (j := 4) (by decide)
  obtain ⟨a5, r5, v5⟩ := argAt hi hc.st (j := 5) (by decide)
  obtain ⟨a13, r13, v13⟩ := argAt hi hc.st (j := 13) (by decide)
  obtain ⟨a14, r14, v14⟩ := argAt hi hc.st (j := 14) (by decide)
  obtain ⟨a15, r15, v15⟩ := argAt hi hc.st (j := 15) (by decide)
  replace v0 : s.mem.readW ((P.lay h.H.D).fr (arg 0)) 32 = P.out := v0
  replace v3 : s.mem.readW ((P.lay h.H.D).fr (arg 3)) 32 = BitVec.ofNat 32 P.K := v3
  replace v4 : s.mem.readW ((P.lay h.H.D).fr (arg 4)) 32 = P.e := v4
  replace v5 : s.mem.readW ((P.lay h.H.D).fr (arg 5)) 32 = BitVec.ofNat 32 P.el := v5
  replace v13 : s.mem.readW ((P.lay h.H.D).fr (arg 13)) 32 = BitVec.ofNat 32 P.scl := v13
  replace v14 : s.mem.readW ((P.lay h.H.D).fr (arg 14)) 32 = P.pre := v14
  replace v15 : s.mem.readW ((P.lay h.H.D).fr (arg 15)) 32 = BitVec.ofNat 32 P.rl := v15
  have wF : ∀ d, d + 4 ≤ frameBytes → InRegions s.wr ((P.lay h.H.D).fr d) 4 := fun d hd => hc.st.inFr hd
  have q0 : State.addr P.B = (P.lay h.H.D).fr 0 := by simp
  have w0 : InRegions s.wr (State.addr P.B) 4 := by rw [q0]; exact wF 0 (by decide)
  have rdA0 : ∀ (m : Mem) (v : BitVec 32) (j : Nat), j < 18 →
      (m.writeW (State.addr P.B) v).readW ((P.lay h.H.D).fr (arg j)) 32 = m.readW ((P.lay h.H.D).fr (arg j)) 32 :=
    fun m v j hj => by rw [q0]; exact rdArg m v (by decide) hj
  have rdS0 : ∀ (m : Mem) (v : BitVec 32),
      (m.writeW (State.addr P.B) v).readW ((P.lay h.H.D).fr sS) 32 = m.readW ((P.lay h.H.D).fr sS) 32 :=
    fun m v => by rw [q0]; exact rdS m v (by decide)
  prun [pubArgs, copyArg, atS, sp0, ld, st, mw, hc.st.sp, hc.aFr hg, hc.rFr hg, wF, hc.slotS, arg_lt,
    a0, r0, v0, a3, r3, v3, a4, r4, v4, a5, r5, v5, a13, r13, v13, a14, r14, v14, a15, r15, v15, rdArg, rdS, w0,
    rdA0, rdS0, movw_val (show oEm < 2 ^ 16 by decide), movw_val (show oRsa < 2 ^ 16 by decide),
    movw_val (show 1024 < 2 ^ 16 by decide), Offset.ofNat_sub_ofNat (w := 32) (show 1024 ≤ P.scl by omega_arith),
    Nat.reduceMul, wl_cons, wl_nil, Nat.reduceAdd]

/-- Before the call. -/
abbrev V1 (P : EP) (σ s : State) : Prop :=
  E1 h g P σ s ∧ PdArgs s P.out P.pre P.e (P.scr + BitVec.ofNat 32 oEm) (P.scr + BitVec.ofNat 32 oRsa) P.K P.el
    P.rl (P.scl - 1024)

theorem pa_vp (P : EP) : VP (E1 h g P) (.block pubArgs) (V1 h g P) := by
  refine VP.blk (blkOk rfl) (fun _ _ _ _ h₁ h₂ => h₁.1.1.st.sp.trans h₂.1.1.st.sp.symm)
    fun σ s ⟨⟨hc, hi, hf⟩, he⟩ => ?_
  have hg := hi.geo
  obtain ⟨σ', ok'⟩ := hg.ok
  refine WP.mono (pa_wp h P hc hi) fun t ⟨m, rd, wr, sp, t0, t1, t2, t3⟩ => ?_
  have q0 : State.addr P.B = (P.lay h.H.D).fr 0 := by simp
  rw [q0] at m
  have fr : Frame [⟨(P.lay h.H.D).fr 0, 64⟩] s.mem t.mem := by
    rw [m]
    exact ((Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Offset.contains _ (Nat.le_refl 0) (by decide)
      (by decide))).trans (wl_frame _ _ _ 1 (by simp))
  have rd0 : ∀ i, i < 16 → stackArg t i = t.mem.readW ((P.lay h.H.D).fr (4 * i)) 32 := by
    intro i hi'
    simp only [stackArg, stackArgAddr, sp, hc.st.sp]
    rw [hc.aFr hg (4 * i) (by unfold frameBytes; omega_arith)]
  have v0 : stackArg t 0 = P.e := by
    rw [rd0 0 (by decide), m, wl_other _ _ _ 1 0 (by decide) (by simp), Mem.readW_writeW_self32]
  have v : ∀ i, 1 ≤ i → i < 6 → stackArg t i = (outv P).getD (i - 1) 0 := fun i h1 h2 => by
    rw [rd0 i (by omega_arith), m, wl_read _ _ _ 1 i h1 (by simp; omega_arith) (by simp)]
  have hK := hi.k1024
  refine ⟨⟨⟨hc.write fr (fun r hr => ?_) (fun r hr => ?_) rd wr sp, hi, hf⟩, ?_⟩, ?_⟩
  · simp only [List.mem_singleton] at hr; subst hr
    exact ⟨(P.lay h.H.D).FR, List.mem_cons_self, Offset.sub_base _ (show 0 + 64 ≤ frameBytes by decide)⟩
  · simp only [List.mem_singleton] at hr; subst hr
    exact Lay.fr_sep (by decide) (by decide) (by decide)
  · refine sbytes_keep fr (o := oEm) (n := P.K) (fun r hr => ?_) (by oomega) he
    simp only [List.mem_singleton] at hr; subst hr
    exact (hg.slot ok' (by oomega) (by rw [hg.F]; decide)).symm
  obtain ⟨ps, hs1⟩ := hi.pubScr
  exact ⟨t0, t1, t2, t3, v0, v 1 (by decide) (by decide), v 2 (by decide) (by decide), v 3 (by decide) (by decide),
    v 4 (by decide) (by decide), v 5 (by decide) (by decide), hi.kv, hi.rlK, hi.el1, hi.elK, ps,
    by have := hi.scl32; omega_arith⟩

/-- `EM` and the call's working space, in `scratch`. -/
theorem call_geo {P : EP} {σ : State} (hi : In h.H.D P σ) :
    State.addr (P.scr + BitVec.ofNat 32 oEm) = State.addr P.scr + BitVec.ofNat 64 oEm ∧
    State.addr (P.scr + BitVec.ofNat 32 oRsa) = State.addr P.scr + BitVec.ofNat 64 oRsa ∧
    Region.Sub ⟨State.addr (P.scr + BitVec.ofNat 32 oEm), P.K⟩ P.SCR ∧
    Region.Sub ⟨State.addr (P.scr + BitVec.ofNat 32 oRsa), (P.scl - 1024) * 8⟩ P.SCR ∧
    Region.Disjoint ⟨State.addr (P.scr + BitVec.ofNat 32 oEm), P.K⟩
      ⟨State.addr (P.scr + BitVec.ofNat 32 oRsa), (P.scl - 1024) * 8⟩ ∧
    P.scr.toNat + P.scl * 8 ≤ 2 ^ 32 ∧ 1025 ≤ P.scl ∧ P.K ≤ 1024 := by
  have hf := hi.ok.fits P.SCR (by simp)
  simp only [Proof.X25519.Arm.addr_toNat] at hf
  have hs := hi.pubScr.2
  have hK := hi.k1024
  have e1 : State.addr (P.scr + BitVec.ofNat 32 oEm) = State.addr P.scr + BitVec.ofNat 64 oEm :=
    addr_add (by unfold oEm; omega_arith)
  have e2 : State.addr (P.scr + BitVec.ofNat 32 oRsa) = State.addr P.scr + BitVec.ofNat 64 oRsa :=
    addr_add (by unfold oRsa; omega_arith)
  refine ⟨e1, e2, ?_, ?_, ?_, hf, hs, hK⟩
  · rw [e1]; exact Offset.sub_base _ (by unfold oEm; omega_arith)
  · rw [e2]; exact Offset.sub_base _ (by unfold oRsa; omega_arith)
  · rw [e1, e2]; exact Offset.disjoint _ (by unfold oEm oRsa; omega_arith) (by unfold oEm; omega_arith)
      (by unfold oRsa; omega_arith)

theorem call_pre {P : EP} {σ s : State} (hr : V1 h g P σ s) :
    (Proof.Rsa.publicPrecomputedCheckedContract abi 104).pre
      (s.callEntry.withRegions (pdRd P.B P.pre P.e (P.scr + BitVec.ofNat 32 oEm) P.K P.el P.rl)
        (pdWr P.out (P.scr + BitVec.ofNat 32 oRsa) P.K (P.scl - 1024))) := by
  obtain ⟨⟨⟨hc, hi, -⟩, -⟩, pa⟩ := hr
  have ok := hi.ok
  have hg := hi.geo
  obtain ⟨e1, e2, sI, sS', dIS, hf, hs1, hK⟩ := call_geo h hi
  have fit := ok.fit
  have hB := ok.B56
  have q0 : State.addr P.B = (P.lay h.H.D).fr 0 := by simp
  have fs := fun {R : Region} (hR : R ∈ (P.lay h.H.D).ro ++ (P.lay h.H.D).rw) => ok.fits R hR
  have hfr : ∀ {R : Region}, R ∈ (P.lay h.H.D).ro ∨ R ∈ (P.lay h.H.D).rw → ∀ {d n : Nat},
      d + n ≤ frameBytes + 56 → Region.Disjoint ⟨(P.lay h.H.D).fr d, n⟩ R := fun hR _ _ hd => ok.stk_fr hR hd
  have dOS : P.OUT.Disjoint P.SCR := List.pairwise_pair.mp ok.wrw
  refine pd_pre pa hc.st.sp hB (by simp only [frameBytes] at fit; omega_arith)
    (by have := fs (R := P.OUT) (by simp); simpa [Proof.X25519.Arm.addr_toNat] using this)
    (by have := fs (R := P.PRE) (by simp); simpa [Proof.X25519.Arm.addr_toNat] using this)
    (by have := fs (R := P.E) (by simp); simpa [Proof.X25519.Arm.addr_toNat] using this)
    (by rw [hg.scr_lt (by decide)]; unfold oEm; omega_arith)
    (by rw [hg.scr_lt (Nat.le_refl _)]; unfold oRsa; omega_arith)
    (ok.rw_ro (w := P.OUT) (r := P.PRE) (by simp) (by simp))
    (ok.rw_ro (w := P.OUT) (r := P.E) (by simp) (by simp))
    (dOS.sub_right sI) (dOS.sub_right sS')
    (by rw [q0]; exact (hfr (R := P.OUT) (.inr (by simp)) (d := 0) (n := 24) (by decide)).symm)
    ((ok.rw_ro (w := P.SCR) (r := P.PRE) (by simp) (by simp)).symm.sub_right sS')
    ((ok.rw_ro (w := P.SCR) (r := P.E) (by simp) (by simp)).symm.sub_right sS') dIS
    (by rw [q0]; exact ((hfr (R := P.SCR) (.inr (by simp)) (d := 0) (n := 24) (by decide)).symm).sub_left sS') ?_
  intro r hr
  have low : (⟨State.addr P.B - BitVec.ofNat 64 104, 104⟩ : Region) = (P.lay h.H.D).LOW := rfl
  rw [low]
  simp only [pdRd, pdWr, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok.low_buf (R := P.PRE) (.inl (by simp))
  · exact ok.low_buf (R := P.E) (.inl (by simp))
  · exact (ok.low_buf (R := P.SCR) (.inr (by simp))).sub_right sI
  · rw [q0]; exact (Lay.fr_low (by decide)).symm
  · exact ok.low_buf (R := P.OUT) (.inr (by simp))
  · exact (ok.low_buf (R := P.SCR) (.inr (by simp))).sub_right sS'

theorem lhB_length (P : EP) (σ : State) : (lhB h P σ).length = h.H.D := by
  rw [lhB, h.valid.2, h.glen]

theorem emB_length {P : EP} (hf : fits h P) (σ : State) : (emB h g P σ).length = P.K := by
  have hf' : 2 * h.H.D + 2 + P.ml ≤ P.K := hf
  have hl := lhB_length h P σ
  simp only [emB, Proof.RsaOaep.emOf, List.length_cons, List.length_append, Proof.Mgf1.xorBytes_length,
    Proof.Mgf1.mgf1_length g.valid, hl, Spec.RsaOaep.zeros, List.length_replicate, seedB, Spec.Rsa.bytesAt,
    List.length_map, List.length_range]
  omega_arith

/-- The masked `EM`, as the call reads it. -/
theorem em_bytes {P : EP} {σ s : State} (hr : E1 h g P σ s) :
    Spec.Rsa.bytesAt s.mem (State.addr (P.scr + BitVec.ofNat 32 oEm)) P.K = emB h g P σ := by
  obtain ⟨⟨-, hi, hf⟩, he⟩ := hr
  have hg := hi.geo
  have hK := hi.k1024
  have hl := emB_length h g hf σ
  rw [← hl]
  refine bytesAt_eq fun i hi' => ?_
  rw [hg.addr (by oomega), VG.Proof.RsaPss.Arm.sa, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  exact he i (by omega_arith)

/-- The result: the encryption. -/
theorem res_of {P : EP} {σ : State} (hi : In h.H.D P σ) (hf : fits h P) :
    Spec.Rsa.publicOpChecked P.nB P.eB (emB h g P σ) =
      Spec.RsaOaep.encrypt h.G g.G P.nB P.eB (labB P σ) (msgB P σ) (seedB h P σ) := by
  have hf' : 2 * h.H.D + 2 + P.ml ≤ P.K := hf
  rw [Proof.RsaOaep.encrypt_some (by rw [h.glen]; simp [Spec.Rsa.bytesAt])
    (by rw [h.glen, nB_length hi, msgB_length]; exact hf'), nB_length hi, msgB_length, h.glen]

theorem call_vp (P : EP) (c : PdImpl) : VP (V1 h g P) (.call c.name c.code) (Fin h g P) := by
  refine VP.callF c.verified c.stack (pdRd P.B P.pre P.e (P.scr + BitVec.ofNat 32 oEm) P.K P.el P.rl)
    (pdWr P.out (P.scr + BitVec.ofNat 32 oRsa) P.K (P.scl - 1024)) (fun _ _ hr => call_pre h g hr)
    (fun σ s hr => ?_) (fun σ s hr => ?_) (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => ?_) (fun σ s s' hr rd wr sp fr _ po => ?_)
  · obtain ⟨⟨⟨hc, hi, -⟩, -⟩, -⟩ := hr
    have ok := hi.ok
    have hs := hc.st
    obtain ⟨e1, e2, sI, sS', dIS, hf, hs1, hK⟩ := call_geo h hi
    have q0 : State.addr P.B = (P.lay h.H.D).fr 0 := by simp
    have hro : ∀ R ∈ (P.lay h.H.D).ro, Covers [R] (s.rd ++ s.wr) := fun R hR =>
      Covers.left (Covers.of_mem fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; rw [hs.rd, ok.rd]; exact List.mem_append_left _ hR)
    have inS : ∀ {o n : Nat}, o + n ≤ P.scl * 8 → Covers [⟨State.addr P.scr + BitVec.ofNat 64 o, n⟩] s.wr :=
      fun hon => Covers.one ⟨P.SCR, by rw [hs.wr, ok.wr]; simp, Offset.contains_base _ hon (by omega_arith)⟩
    have inO : Covers [P.OUT] s.wr := Covers.of_mem fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [hs.wr, ok.wr]; simp
    have wr' : Covers (pdWr P.out (P.scr + BitVec.ofNat 32 oRsa) P.K (P.scl - 1024)) s.wr :=
      Covers.cons inO (by rw [e2]; exact inS (by unfold oRsa; omega_arith))
    refine ⟨Covers.append_left ((hro P.PRE (by simp)).cons ((hro P.E (by simp)).cons ?_)) wr'.right, wr'⟩
    refine Covers.cons ?_ (Covers.cons ?_ Covers.nil)
    · rw [e1]; exact (inS (by unfold oEm; omega_arith)).right
    · rw [q0]; exact (Covers.one (hs.inFr (by show 0 + 24 ≤ frameBytes; decide))).right
  · rw [hr.1.1.1.st.sp]; exact hr.1.1.2.1.ok.B56
  · exact pd_pub h₁.2 h₂.2 (by rw [h₁.1.1.1.st.sp, h₂.1.1.1.st.sp])
      (by rw [(h₁.1.1.1.st.ro_words (R := P.PRE) (by simp) rfl).trans h₁.1.1.2.1.pw,
        (h₂.1.1.1.st.ro_words (R := P.PRE) (by simp) rfl).trans h₂.1.1.2.1.pw])
      (by rw [(h₁.1.1.1.st.ro (R := P.E) (by simp)).trans h₁.1.1.2.1.eB, (h₂.1.1.1.st.ro (R := P.E) (by simp)).trans
        h₂.1.1.2.1.eB]) _ _
  · obtain ⟨he1, pa⟩ := hr
    obtain ⟨⟨hc, hi, hf⟩, he⟩ := he1
    have ok := hi.ok
    have hs := hc.st
    obtain ⟨e1, e2, sI, sS', dIS, hfit, hs1, hK⟩ := call_geo h hi
    have low : FrameStack.belowA s.sp 104 = (P.lay h.H.D).LOW := by rw [hs.sp]; exact ok.low_eq
    rw [low] at fr
    have fr' : Frame [P.OUT, ⟨State.addr (P.scr + BitVec.ofNat 32 oRsa), (P.scl - 1024) * 8⟩, (P.lay h.H.D).LOW]
        s.mem s'.mem := fr
    have hct : Ctx (P.lay h.H.D) P.scr σ s' := hc.write fr' (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact ⟨P.OUT, by simp, fun _ h => h⟩
      · exact ⟨P.SCR, by simp, sS'⟩
      · exact ⟨(P.lay h.H.D).LOW, by simp, fun _ h => h⟩) (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact ok.stk_fr (R := P.OUT) (.inr (by simp)) (d := sS) (n := 4) (by show sS + 4 ≤ frameBytes + 56; decide)
      · exact (ok.stk_fr (R := P.SCR) (.inr (by simp)) (d := sS) (n := 4)
          (by show sS + 4 ≤ frameBytes + 56; decide)).sub_right sS'
      · exact Lay.fr_low (by decide) (by have := ok.B56; have := P.B.isLt; omega_arith)) rd wr sp
    refine ⟨⟨hi, hct.st⟩, fun hp => ?_⟩
    have := pd_post pa po P.nB (nB_length hi) (by rw [(hs.ro_words (R := P.PRE) (by simp) rfl).trans hi.pw]; exact hp)
    rw [(hs.ro (R := P.E) (by simp)).trans hi.eB, em_bytes h g ⟨⟨hc, hi, hf⟩, he⟩, res_of h g hi hf] at this
    exact this

end VG.Proof.RsaOaep.Arm.Enc

end

/-!
# RSAES-OAEP encryption with a precomputed public key on ARMv7: `EM` masked

`DB` (after the seed) masked with MGF1 of the seed, then the seed with MGF1
of the masked `DB` (`mgf_vp`, with the slots that `dbArgs` and `seedArgs`
set, `MgfSlots.lean`): `EM = Proof.RsaOaep.emOf …` (`mask_vp`).
-/

@[expose] public section

namespace VG.Proof.RsaOaep.Arm.Enc

open VG VG.Arm VG.Impl.RsaOaep.Arm VG.Proof.RsaPkcs1Sig.Arm VG.Proof.RsaPss.Arm VG.Proof.RsaOaep.Arm
open VG.Impl.RsaPss.Arm (sp0 ld st mw atS frameBytes sS oRsa arg sCtr sDone)
open VG.Proof.Rsa.Arm.Recover (VP)

/-! ## The pieces -/

variable (h g : OHash)

/-- `DB` before masking. -/
abbrev dbB (P : EP) (σ : State) : List Byte :=
  lhB h P σ ++ Spec.RsaOaep.zeros (P.K - P.ml - 2 * h.H.D - 2) ++ 0x01 :: msgB P σ

/-- `DB` masked. -/
abbrev mdbB (P : EP) (σ : State) : List Byte :=
  Spec.Mgf1.xorBytes (dbB h P σ) (Spec.Mgf1.mgf1 g.G (seedB h P σ) (P.K - h.H.D - 1))

/-- What the masking keeps: `EM`'s first byte, zero. -/
abbrev X0 (P : EP) (σ : State) (m : Mem) : Prop := K0 h P σ ∧ emV P.scr m 0 = 0

theorem seedB_length (P : EP) (σ : State) : (seedB h P σ).length = h.H.D := by simp [Spec.Rsa.bytesAt]

theorem dbB_length {P : EP} (hf : fits h P) (σ : State) : (dbB h P σ).length = P.K - h.H.D - 1 := by
  have hfit : 2 * h.H.D + 2 + P.ml ≤ P.K := hf
  simp only [dbB, List.length_append, List.length_cons, lhB_length, msgB_length, Spec.RsaOaep.zeros,
    List.length_replicate]
  omega_arith

theorem mdbB_length {P : EP} (hf : fits h P) (σ : State) : (mdbB h g P σ).length = P.K - h.H.D - 1 := by
  rw [mdbB, Proof.Mgf1.xorBytes_length, dbB_length h hf, Proof.Mgf1.mgf1_length g.valid]; omega_arith

theorem x0_keep {P : EP} (hg : Geo (P.lay h.H.D) P.scr) {dOff dl : Nat} (hfd : dOff + dl ≤ oBuf) (h0 : 0 < dOff) :
    ∀ σ m m', X0 h P σ m → Frame (mgfW g (P.lay h.H.D) P.scr dOff dl) m m' → X0 h P σ m' :=
  fun _ _ _ ⟨k, z⟩ hf => ⟨k, by
    rw [emV, ← z]
    exact hf _ fun r hr => mgfW_byte g hg hfd (o := oEm + 0) (by oomega) (by oomega) r hr _
      (Region.contains_self _ _)⟩

/-- The slots for masking `DB` with the seed. -/
theorem db_vp (P : EP) :
    VP (fun σ s => E0 h P σ s ∧ Proof.RsaOaep.EmAt (emV P.scr s.mem) P.K h.H.D (seedB h P σ) (lhB h P σ)
        (msgB P σ) P.ml)
      (.block (dbArgs h.H 3))
      (fun σ s => Ctx (P.lay h.H.D) P.scr σ s ∧
        (X0 h P σ s.mem ∧ Sl (P.lay h.H.D) P.scr (oEm + 1) h.H.D (oEm + 1 + h.H.D) (P.K - h.H.D - 1) s.mem) ∧
        (∀ i < P.K - h.H.D - 1, s.mem (VG.Proof.RsaPss.Arm.sa P.scr (oEm + 1 + h.H.D + i)) = (dbB h P σ).getD i 0) ∧
        ∀ i < h.H.D, s.mem (VG.Proof.RsaPss.Arm.sa P.scr (oEm + 1 + i)) = (seedB h P σ).getD i 0) := by
  refine VP.blk (blkOk rfl) (fun _ _ _ _ h₁ h₂ => h₁.1.1.st.sp.trans h₂.1.1.st.sp.symm)
    fun σ s ⟨⟨hc, hi, hf⟩, em⟩ => ?_
  have hg := hi.geo
  obtain ⟨σ', ok⟩ := hg.ok
  have hK := hi.k1024
  have hD := h.D_le
  have hfit : 2 * h.H.D + 2 + P.ml ≤ P.K := hf
  obtain ⟨⟨a3, r3, v3⟩, -⟩ := argV h hi hc.st
  have hw : WP isa (.block (dbArgs h.H 3)) s fun t =>
      t.mem = (((s.mem.writeW ((P.lay h.H.D).fr sDst) (P.scr + BitVec.ofNat 32 (oEm + 1 + h.H.D))).writeW
        ((P.lay h.H.D).fr sDstLen) (BitVec.ofNat 32 (P.K - h.H.D - 1))).writeW ((P.lay h.H.D).fr sSrc)
          (P.scr + BitVec.ofNat 32 (oEm + 1))).writeW ((P.lay h.H.D).fr sSrcLen) (BitVec.ofNat 32 h.H.D) ∧
      t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp := by
    prun [dbArgs, atS, sp0, ld, st, mw, hc.st.sp, hc.aFr hg, hc.rFr hg, hc.wFr hg, hc.slotS, a3, r3, v3, arg_lt, sDst_lt, sDstLen_lt, sSrc_lt, sSrcLen_lt,
      movw_val (show oEm + 1 + h.H.D < 2 ^ 16 by oomega), movw_val (show h.H.D + 1 < 2 ^ 16 by omega_arith),
      movw_val (show oEm + 1 < 2 ^ 16 by decide), movw_val (show h.H.D < 2 ^ 16 by omega_arith),
      Offset.ofNat_sub_ofNat (show h.H.D + 1 ≤ P.K by omega_arith), Nat.sub_add_eq]
  refine WP.mono hw fun t ⟨m, rd, wr, sp⟩ => ?_
  have fr : Frame [slotR (P.lay h.H.D) sDst, slotR (P.lay h.H.D) sDstLen, slotR (P.lay h.H.D) sSrc,
      slotR (P.lay h.H.D) sSrcLen] s.mem t.mem := by
    rw [m]
    exact (((slot_frame _ _ _ _).mono (by simp)).trans ((slot_frame _ _ _ _).mono (by simp))).trans
      ((slot_frame _ _ _ _).mono (by simp)) |>.trans ((slot_frame _ _ _ _).mono (by simp))
  have dis : ∀ o n, o + n ≤ oRsa → ∀ r ∈ [slotR (P.lay h.H.D) sDst, slotR (P.lay h.H.D) sDstLen,
      slotR (P.lay h.H.D) sSrc, slotR (P.lay h.H.D) sSrcLen], (sR P.scr o n).Disjoint r := by
    intro o n hon r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact (hg.slot ok hon (by rw [hg.F]; decide)).symm
  have db := em.db (lhB_length h P σ) (msgB_length P σ) hfit
  refine ⟨hc.write fr (fun r hr => ?_) (fun r hr => ?_) rd wr sp, ⟨⟨⟨hi, hf⟩, ?_⟩, ?_, ?_, ?_, ?_⟩,
    fun i hi' => ?_, fun i hi' => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact slotW hg (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact slotSep (by decide) (by decide) (by decide)
  · rw [emV, ← em.z0]
    exact sbytes_keep fr (dis _ _ (by oomega)) (by oomega) (o := oEm) (n := 1) (f := fun _ => s.mem (VG.Proof.RsaPss.Arm.sa P.scr oEm))
      (fun i hi => by rw [show i = 0 by omega_arith, Nat.add_zero]) 0 (by decide)
  · rw [m, slot_ww _ _ (by decide) (by decide) (by decide), Mem.readW_writeW_self32]
  · rw [m, Mem.readW_writeW_self32]
  · rw [m, slot_ww _ _ (by decide) (by decide) (by decide), slot_ww _ _ (by decide) (by decide) (by decide),
      slot_ww _ _ (by decide) (by decide) (by decide), Mem.readW_writeW_self32]
  · rw [m, slot_ww _ _ (by decide) (by decide) (by decide), slot_ww _ _ (by decide) (by decide) (by decide),
      Mem.readW_writeW_self32]
  · rw [← db i hi', emV, show oEm + (1 + h.H.D + i) = oEm + 1 + h.H.D + i by oomega]
    exact sbytes_keep fr (dis _ _ (by oomega)) (by oomega) (o := oEm + 1 + h.H.D) (n := P.K - h.H.D - 1)
      (f := fun i => s.mem (VG.Proof.RsaPss.Arm.sa P.scr (oEm + 1 + h.H.D + i))) (fun _ _ => rfl) i hi'
  · rw [← em.sd i hi', emV, show oEm + (1 + i) = oEm + 1 + i by oomega]
    exact sbytes_keep fr (dis _ _ (by oomega)) (by oomega) (o := oEm + 1) (n := h.H.D)
      (f := fun i => s.mem (VG.Proof.RsaPss.Arm.sa P.scr (oEm + 1 + i))) (fun _ _ => rfl) i hi'

/-- The slots for masking the seed with the masked `DB`. -/
theorem seed_vp (P : EP) :
    VP (fun σ s => Ctx (P.lay h.H.D) P.scr σ s ∧
        (X0 h P σ s.mem ∧ Sl (P.lay h.H.D) P.scr (oEm + 1) h.H.D (oEm + 1 + h.H.D) (P.K - h.H.D - 1) s.mem) ∧
        (∀ i < P.K - h.H.D - 1, s.mem (VG.Proof.RsaPss.Arm.sa P.scr (oEm + 1 + h.H.D + i)) =
          (dbB h P σ).getD i 0 ^^^ (Spec.Mgf1.mgf1 g.G (seedB h P σ) (P.K - h.H.D - 1)).getD i 0) ∧
        ∀ i < h.H.D, s.mem (VG.Proof.RsaPss.Arm.sa P.scr (oEm + 1 + i)) = (seedB h P σ).getD i 0)
      (.block (seedArgs h.H 3))
      (fun σ s => Ctx (P.lay h.H.D) P.scr σ s ∧
        (X0 h P σ s.mem ∧ Sl (P.lay h.H.D) P.scr (oEm + 1 + h.H.D) (P.K - h.H.D - 1) (oEm + 1) h.H.D s.mem) ∧
        (∀ i < h.H.D, s.mem (VG.Proof.RsaPss.Arm.sa P.scr (oEm + 1 + i)) = (seedB h P σ).getD i 0) ∧
        ∀ i < P.K - h.H.D - 1, s.mem (VG.Proof.RsaPss.Arm.sa P.scr (oEm + 1 + h.H.D + i)) = (mdbB h g P σ).getD i 0) := by
  refine VP.blk (blkOk rfl) (fun _ _ _ _ h₁ h₂ => h₁.1.st.sp.trans h₂.1.st.sp.symm)
    fun σ s ⟨hc, ⟨⟨⟨hi, hf⟩, z0⟩, _⟩, hdb, hsd⟩ => ?_
  have hg := hi.geo
  obtain ⟨σ', ok⟩ := hg.ok
  have hK := hi.k1024
  have hD := h.D_le
  have hfit : 2 * h.H.D + 2 + P.ml ≤ P.K := hf
  obtain ⟨⟨a3, r3, v3⟩, -⟩ := argV h hi hc.st
  have hw : WP isa (.block (seedArgs h.H 3)) s fun t =>
      t.mem = (((s.mem.writeW ((P.lay h.H.D).fr sDst) (P.scr + BitVec.ofNat 32 (oEm + 1))).writeW
        ((P.lay h.H.D).fr sDstLen) (BitVec.ofNat 32 h.H.D)).writeW ((P.lay h.H.D).fr sSrc)
          (P.scr + BitVec.ofNat 32 (oEm + 1 + h.H.D))).writeW ((P.lay h.H.D).fr sSrcLen)
            (BitVec.ofNat 32 (P.K - h.H.D - 1)) ∧
      t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp := by
    prun [seedArgs, atS, sp0, ld, st, mw, hc.st.sp, hc.aFr hg, hc.rFr hg, hc.wFr hg, hc.slotS, a3, r3, v3, arg_lt,
      sDst_lt, sDstLen_lt, sSrc_lt, sSrcLen_lt,
      movw_val (show oEm + 1 + h.H.D < 2 ^ 16 by oomega), movw_val (show h.H.D + 1 < 2 ^ 16 by omega_arith),
      movw_val (show oEm + 1 < 2 ^ 16 by decide), movw_val (show h.H.D < 2 ^ 16 by omega_arith),
      Offset.ofNat_sub_ofNat (show h.H.D + 1 ≤ P.K by omega_arith), Nat.sub_add_eq]
  refine WP.mono hw fun t ⟨m, rd, wr, sp⟩ => ?_
  have fr : Frame [slotR (P.lay h.H.D) sDst, slotR (P.lay h.H.D) sDstLen, slotR (P.lay h.H.D) sSrc,
      slotR (P.lay h.H.D) sSrcLen] s.mem t.mem := by
    rw [m]
    exact (((slot_frame _ _ _ _).mono (by simp)).trans ((slot_frame _ _ _ _).mono (by simp))).trans
      ((slot_frame _ _ _ _).mono (by simp)) |>.trans ((slot_frame _ _ _ _).mono (by simp))
  have dis : ∀ o n, o + n ≤ oRsa → ∀ r ∈ [slotR (P.lay h.H.D) sDst, slotR (P.lay h.H.D) sDstLen,
      slotR (P.lay h.H.D) sSrc, slotR (P.lay h.H.D) sSrcLen], (sR P.scr o n).Disjoint r := by
    intro o n hon r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact (hg.slot ok hon (by rw [hg.F]; decide)).symm
  have hdl := dbB_length h hf σ
  have hml := Proof.Mgf1.mgf1_length g.valid (seedB h P σ) (P.K - h.H.D - 1)
  refine ⟨hc.write fr (fun r hr => ?_) (fun r hr => ?_) rd wr sp, ⟨⟨⟨hi, hf⟩, ?_⟩, ?_, ?_, ?_, ?_⟩,
    sbytes_keep fr (dis _ _ (by oomega)) (by oomega) hsd, fun i hi' => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact slotW hg (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact slotSep (by decide) (by decide) (by decide)
  · rw [emV, ← z0]
    exact sbytes_keep fr (dis _ _ (by oomega)) (by oomega) (o := oEm) (n := 1) (f := fun _ => s.mem (VG.Proof.RsaPss.Arm.sa P.scr oEm))
      (fun i hi => by rw [show i = 0 by omega_arith, Nat.add_zero]) 0 (by decide)
  · rw [m, slot_ww _ _ (by decide) (by decide) (by decide), Mem.readW_writeW_self32]
  · rw [m, Mem.readW_writeW_self32]
  · rw [m, slot_ww _ _ (by decide) (by decide) (by decide), slot_ww _ _ (by decide) (by decide) (by decide),
      slot_ww _ _ (by decide) (by decide) (by decide), Mem.readW_writeW_self32]
  · rw [m, slot_ww _ _ (by decide) (by decide) (by decide), slot_ww _ _ (by decide) (by decide) (by decide),
      Mem.readW_writeW_self32]
  · rw [mdbB, Proof.Mgf1.xorBytes_getD (by omega_arith) (by omega_arith)]
    exact sbytes_keep fr (dis _ _ (by oomega)) (by oomega) hdb i hi'

/-- `EM` masked, byte by byte. -/
theorem emB_getD {P : EP} (hf : fits h P) (σ : State) {i : Nat} (hi : i < P.K) :
    (emB h g P σ).getD i 0 = if i = 0 then 0 else if i < 1 + h.H.D then
      (seedB h P σ).getD (i - 1) 0 ^^^ (Spec.Mgf1.mgf1 g.G (mdbB h g P σ) h.H.D).getD (i - 1) 0
      else (mdbB h g P σ).getD (i - 1 - h.H.D) 0 := by
  have hfit : 2 * h.H.D + 2 + P.ml ≤ P.K := hf
  have hsl := seedB_length h P σ
  have hml := Proof.Mgf1.mgf1_length g.valid (mdbB h g P σ) h.H.D
  show (0 :: (Spec.Mgf1.xorBytes (seedB h P σ) (Spec.Mgf1.mgf1 g.G (mdbB h g P σ) h.H.D) ++ mdbB h g P σ)).getD i 0 = _
  cases i with
  | zero => rfl
  | succ i =>
    rw [List.getD_cons_succ, ite_eq_right (by omega_arith), Proof.Mgf1.getD_append, Proof.Mgf1.xorBytes_length, hsl, hml,
      Nat.min_self, Nat.add_sub_cancel]
    by_cases h1 : i < h.H.D
    · rw [ite_eq_left h1, ite_eq_left (by omega_arith), Proof.Mgf1.xorBytes_getD (by omega_arith) (by omega_arith)]
    · rw [ite_eq_right h1, ite_eq_right (by omega_arith)]

/-- MGF1's table, the argument 17, in a buffer only read. -/
theorem tbl_of {D : Nat} {P : EP} {σ : State} (hi : In D P σ) :
    ∃ R ∈ (P.lay D).ro, ∀ o, o + 4 ≤ 44 → R.Contains (tA ((P.lay D).argv.getD 17 0) o) 4 := by
  have hf := hi.ok.fits P.TAB (by simp)
  simp only [Sig.tableRegion, Proof.X25519.Arm.addr_toNat] at hf
  refine ⟨P.TAB, by simp, fun o ho => ?_⟩
  show (⟨State.addr P.tab, 11 * (32 / 8)⟩ : Region).Contains (State.addr (P.tab + BitVec.ofNat 32 o)) 4
  rw [VG.Arm.addr_add (by omega_using [hf, ho])]
  exact Offset.contains_base _ (by omega_using [ho]) (by omega_using [ho])

/-- `EM` masked, from `EM` before masking, with MGF1's hash function `g`,
whose functions the table reaches (`hT`). -/
theorem mask_vp (P : EP) {f : Fns} (hT : ∀ σ, P.T σ → TabFacts g.H f P.tab P.ai P.au P.af σ)
    (fne : f.init ≠ [] ∧ f.upd ≠ [] ∧ f.fin ≠ []) :
    VP (fun σ s => (E0 h P σ s ∧ Proof.RsaOaep.EmAt (emV P.scr s.mem) P.K h.H.D (seedB h P σ) (lhB h P σ)
        (msgB P σ) P.ml) ∧ s.syms = σ.syms)
      (.seq (.block (dbArgs h.H 3)) (.seq (mgfXor f 17) (.seq (.block (seedArgs h.H 3)) (mgfXor f 17))))
      (fun σ s => E1 h g P σ s ∧ s.syms = σ.syms) := by
  by_cases hP : ∃ σ, In h.H.D P σ ∧ fits h P
  swap
  · exact VP.empty fun σ s hs => hP ⟨σ, hs.1.1.2.1, hs.1.1.2.2⟩
  obtain ⟨σ₀, hi₀, hf⟩ := hP
  have hg := hi₀.geo
  have hK := hi₀.k1024
  have hD := h.D_le
  have hD0 := h.D_pos
  have hfit : 2 * h.H.D + 2 + P.ml ≤ P.K := hf
  have tab : ∀ σ m, X0 h P σ m → TabFacts g.H f ((P.lay h.H.D).argv.getD 17 0) P.ai P.au P.af σ :=
    fun σ m hx => hT σ hx.1.1.tabT
  have P1 := mpOf g hg (so := oEm + 1) (sl := h.H.D) (dOff := oEm + 1 + h.H.D) (dl := P.K - h.H.D - 1) hD0
    (by omega_arith) (by oomega) (by oomega) (.inl (Nat.le_refl _)) (seed := seedB h P) (seedB_length h P)
    (x0_keep h g hg (by oomega) (by oomega)) (by simp) (tbl_of hi₀) tab fne
  have P2 := mpOf g hg (so := oEm + 1 + h.H.D) (sl := P.K - h.H.D - 1) (dOff := oEm + 1) (dl := h.H.D)
    (by omega_arith) hD0 (by oomega) (by oomega) (.inr (Nat.le_refl _)) (seed := mdbB h g P) (mdbB_length h g hf)
    (x0_keep h g hg (by oomega) (by oomega)) (by simp) (tbl_of hi₀) tab fne
  refine VP.seq (VP.syms (db_vp h P)) (VP.seq (mgf_vp g P1 (dstv := fun σ i => (dbB h P σ).getD i 0)
    (arg_lt (by decide)))
    (VP.seq (VP.syms (seed_vp h g P)) ((mgf_vp g P2 (dstv := fun σ i => (seedB h P σ).getD i 0)
      (arg_lt (by decide))).mono
      (fun _ _ hh => hh) fun σ s ⟨⟨hc, ⟨⟨⟨hi, _⟩, z0⟩, _⟩, hsd, hdb⟩, sy⟩ => ⟨⟨⟨hc, hi, hf⟩, fun i hi' => ?_⟩, sy⟩)))
  rw [emB_getD h g hf σ hi']
  by_cases h0 : i = 0
  · rw [ite_eq_left h0, h0]; exact z0
  rw [ite_eq_right h0]
  by_cases h1 : i < 1 + h.H.D
  · rw [ite_eq_left h1, emV, show oEm + i = oEm + 1 + (i - 1) by oomega]
    exact hsd _ (by omega_arith)
  · rw [ite_eq_right h1, emV, show oEm + i = oEm + 1 + h.H.D + (i - 1 - h.H.D) by oomega]
    exact hdb _ (by omega_arith)

end VG.Proof.RsaOaep.Arm.Enc

end

/-! ### `RsaOaep.Arm.EncBody`, which only this module used -/

section

/-!
# RSAES-OAEP encryption with a precomputed public key on ARMv7: the body

The digest length of the label's hash function's table (`len_vp`), and, for
that length (`byLen_vp`), the checks, then zeros to `out` if the message
does not fit (`fail_vp`), or `EM` (`em_vp`), its masks (`mask_vp`) and the
call (`pa_vp`, `call_vp`): `body_vp`.
-/

@[expose] public section

namespace VG.Proof.RsaOaep.Arm.Enc

open VG VG.Arm VG.Impl.RsaOaep.Arm VG.Proof.RsaPkcs1Sig.Arm VG.Proof.RsaPss.Arm VG.Proof.RsaOaep.Arm
open VG.Proof.Rsa.Arm.Recover (VP)

/-- Two runs of `(a; b); c` are two runs of `a; (b; c)`. -/
theorem relCT_unassoc {P Q : State → State → Prop} {a b c : Prog isa}
    (h : RelCT isa P (.seq a (.seq b c)) Q) : RelCT isa P (.seq (.seq a b) c) Q := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  cases e₁ with
  | seq e₁ c₁ =>
    cases e₁ with
    | seq a₁ b₁ =>
      cases e₂ with
      | seq e₂ c₂ =>
        cases e₂ with
        | seq a₂ b₂ =>
          obtain ⟨ht, hq⟩ := h _ _ _ _ _ _ hp (.seq a₁ (.seq b₁ c₁)) (.seq a₂ (.seq b₂ c₂))
          simp only [List.append_assoc] at ht ⊢
          exact ⟨ht, hq⟩

theorem vp_unassoc {F G : State → State → Prop} {a b c : Prog isa} (h : VP F (.seq a (.seq b c)) G) :
    VP F (.seq (.seq a b) c) G :=
  ⟨fun σ s hs => WP.assoc' (h.wp σ s hs), relCT_unassoc h.ct⟩

variable (h : OHash)

/-- A stage, with what follows it, keeping the addresses of the statics. -/
abbrev Sy (F : State → State → Prop) (σ s : State) : Prop := F σ s ∧ s.syms = σ.syms

/-- After the checks, when the message fits, with the label's hash function
`h` and MGF1's `g`. -/
theorem main_vp (P : EP) (g : OHash) {f : Fns} (hT : ∀ σ, P.T σ → TabFacts g.H f P.tab P.ai P.au P.af σ)
    (hTL : ∀ σ, P.TL σ → TabFacts h.H f P.tabL P.aiL P.auL P.afL σ)
    (fne : f.init ≠ [] ∧ f.upd ≠ [] ∧ f.fin ≠ []) (c : PdImpl) :
    VP (Sy (E0 h P)) (encMain h.H f c.name c.code) (Sy (Fin h g P)) := by
  show VP _ (.seq (encEm h.H f) (.seq (.block (dbArgs h.H 3)) (.seq (mgfXor f 17) (.seq (.block (seedArgs h.H 3))
    (.seq (mgfXor f 17) (.seq (.block pubArgs) (.call c.name c.code))))))) _
  refine (em_vp h P hTL fne).seq (VP.assoc (VP.assoc (VP.assoc ?_)))
  exact (vp_unassoc (vp_unassoc (mask_vp h g P hT fne))).seq (VP.syms ((pa_vp h g P).seq (call_vp h g P c)))

/-- The digest length of the label's hash function's table to `r1`. -/
theorem len_vp (P : EP) {f : Fns} (hTL : ∀ σ, P.TL σ → TabFacts h.H f P.tabL P.aiL P.auL P.afL σ) :
    VP (S h P) (.block (lenLoad 16)) (fun σ s => S h P σ s ∧ s.gpr .r1 = BitVec.ofNat 32 h.H.D) := by
  by_cases hP : ∃ σ, In h.H.D P σ
  swap
  · exact VP.empty fun σ s hs => hP ⟨σ, hs.1⟩
  obtain ⟨σ₀, hi₀⟩ := hP
  obtain ⟨tR, tRo, tC⟩ := tblL_of hi₀
  show VP _ (.block ([Impl.RsaPss.Arm.ld .r1 (Impl.RsaPss.Arm.arg 16)] ++ [.ldr .r1 .r1 24])) _
  refine VP.block_append (G := fun σ s => S h P σ s ∧ s.gpr .r1 = P.tabL)
    (VP.ldrSp (c := [(.r1, Impl.RsaPss.Arm.arg 16)]) (fun _ _ _ _ h₁ h₂ => h₁.2.sp.trans h₂.2.sp.symm)
      fun σ s hs => ?_)
    (VP.taint [.r1] lenWord_cert (fun _ _ _ _ h₁ h₂ r hr => ?_) fun σ s hs => ?_)
  · obtain ⟨hi, st⟩ := id hs
    obtain ⟨a16, r16, v16⟩ := argAt hi st (j := 16) (by decide)
    replace v16 : s.mem.readW ((P.lay h.H.D).fr (Impl.RsaPss.Arm.arg 16)) 32 = P.tabL := v16
    have hw : WP isa (.block [.ldrSp .r1 (Impl.RsaPss.Arm.arg 16)]) s fun t => t = s.setReg .r1 P.tabL := by
      apply WP.of_runBlock
      simp only [runBlock_cons, exec, arg_lt (show 16 < 18 by decide), ↓reduceIte, State.load32, st.sp, a16,
        r16, v16, Option.map_some, runStep_some, runBlock_nil]
      simp
    refine WP.mono hw fun t e => ?_
    subst e
    exact ⟨⟨hi, st.regs rfl rfl rfl rfl⟩, by simp only [VG.Arm.RegUpd.gpr_setReg, ↓reduceIte]⟩
  · simp only [List.mem_singleton] at hr; subst hr; rw [h₁.2, h₂.2]
  · obtain ⟨⟨hi, st⟩, h1⟩ := hs
    have T := hTL σ hi.tabTL
    refine WP.mono (wp_ldrT (by decide) h1 (St_roR st tRo (tC 24 (by decide)))
      ((St_roW st tRo (tC 24 (by decide))).trans T.d)) fun t e => ?_
    subst e
    exact ⟨⟨hi, st.regs rfl rfl rfl rfl⟩, by simp only [VG.Arm.RegUpd.gpr_setReg, ↓reduceIte]⟩

/-- The tail for a digest length, which is all it uses of the hash
function's shape. -/
theorem encTail_D {G G' : Impl.Pbkdf2.Stream.Arm.Hash} (hD : G.D = G'.D) (f : Fns) (n : String) (c : Prog isa) :
    encTail G f n c = encTail G' f n c := by
  simp only [encTail, encMain, encEm, encChk, seedSet, lhSet, dbArgs, seedArgs, hD]

/-- The body. -/
theorem body_vp (P : EP) (g : OHash) {f : Fns} (hT : ∀ σ, P.T σ → TabFacts g.H f P.tab P.ai P.au P.af σ)
    (hTL : ∀ σ, P.TL σ → TabFacts h.H f P.tabL P.aiL P.auL P.afL σ)
    (fne : f.init ≠ [] ∧ f.upd ≠ [] ∧ f.fin ≠ []) (c : PdImpl) :
    VP (Sy (S h P)) (encBody f c.name c.code) (Sy (Fin h g P)) := by
  show VP _ (.seq (.block (lenLoad 16)) (byLen (fun d => encTail (ofLen d) f c.name c.code) lens)) _
  refine (VP.syms (len_vp h P hTL)).seq (byLen_vp (D := h.H.D) (by have := h.D_le; omega_using [this]) (fun _ _ hs => hs.1.2)
    (fun σ s v ⟨⟨⟨hi, st⟩, r1⟩, sy⟩ => ⟨⟨⟨hi, st.regs rfl rfl rfl rfl⟩, r1⟩, sy⟩) ?_ h.lens lens_certs)
  show VP _ (encTail (ofLen h.H.D) f c.name c.code) _
  rw [encTail_D (G := ofLen h.H.D) (G' := h.H) rfl]
  show VP _ (.seq (.block (encChk h.H)) (.ite .ne encFail (encMain h.H f c.name c.code))) _
  refine ((VP.syms (chk_vp h P)).mono (fun _ _ ⟨⟨s', _⟩, sy⟩ => ⟨s', sy⟩) fun _ _ x => x).seq
    (VP.ite (fun _ _ _ _ h₁ h₂ => by
      rw [VG.Proof.X25519.Arm.eval_ne, VG.Proof.X25519.Arm.eval_ne, h₁.1.2.2, h₂.1.2.2])
    ((VP.syms (fail_vp h g P)).mono (fun _ _ ⟨⟨a, b⟩, c⟩ => ⟨⟨a, c⟩, b⟩) fun _ _ x => x) ?_)
  refine (main_vp h P g hT hTL fne c).mono (fun σ s ⟨⟨⟨hc, hi, z⟩, sy⟩, e⟩ => ⟨⟨hc, hi, ?_⟩, sy⟩) fun _ _ hh => hh
  rw [VG.Proof.X25519.Arm.eval_ne, z] at e
  simpa using e

end VG.Proof.RsaOaep.Arm.Enc

end

end

/-! ### `RsaOaep.Arm.DecSat`, which only this module used -/

section

/-!
# RSAES-OAEP decryption on ARMv7: the contract is satisfiable

A state that meets `decryptMdTablesContract` (`dec_sat`), with both hash
functions the table of any `w` of `vs`: a modulus of 64 bytes, `e`, `p`,
`q`, `dP`, `dQ` and `qInv` of one byte, an empty label, the working space it
needs, the stack arguments at `0x8000`, and the table, both arguments, at
`0x300000` (`withTable`).
-/

@[expose] public section

namespace VG.Proof.RsaOaep.Arm.Dec

open VG VG.Arm
open VG.Proof.HashTable.Arm (TVar tables tableOf names withTable withTable_held held_twL withTable_below)
open VG.Proof.HashTable (symsOf32_distinct2)

/-- The state, but for the table. -/
def satState : State where
  gpr r := match r with
    | .r0 => 0x1000 | .r1 => 64 | .r2 => 0x1100 | .r3 => 0x2000 | _ => 0
  sp := 0x8000
  n := false
  z := false
  c := false
  v := false
  mem a := if a = 0x8000 then 0x40 else
    if a = 0x8005 then 0x21 else
    if a = 0x8008 then 1 else
    if a = 0x800d then 0x31 else
    if a = 0x8010 then 1 else
    if a = 0x8015 then 0x32 else
    if a = 0x8018 then 1 else
    if a = 0x801d then 0x33 else
    if a = 0x8020 then 1 else
    if a = 0x8025 then 0x34 else
    if a = 0x8028 then 1 else
    if a = 0x802d then 0x35 else
    if a = 0x8030 then 1 else
    if a = 0x8035 then 0x36 else
    if a = 0x803d then 0x37 else
    if a = 0x8040 then 0x40 else
    if a = 0x8046 then 1 else
    if a = 0x8048 then 0x20 else
    if a = 0x8049 then 8 else
    if a = 0x804e then 0x30 else
    if a = 0x8052 then 0x30 else 0
  rd := [⟨0x2000, 64⟩, ⟨0x2100, 1⟩, ⟨0x3100, 1⟩, ⟨0x3200, 1⟩, ⟨0x3300, 1⟩, ⟨0x3400, 1⟩, ⟨0x3500, 1⟩,
    ⟨0x3600, 0⟩, ⟨0x3700, 64⟩, ⟨0x300000, 44⟩, ⟨0x300000, 44⟩, ⟨0x8000, 84⟩]
  wr := [⟨0x1000, 64⟩, ⟨0x1100, 8⟩, ⟨0x10000, 2080 * 8⟩]

theorem dec_sat {vs : List TVar} {w : TVar} (hw : w ∈ vs) (hl : (names vs).length < 2 ^ 24) :
    ∃ s, (spec (tables vs)).pre s := by
  refine ⟨withTable satState vs w, ?_⟩
  obtain hA : ∀ j < 21, (stackArgAddr satState j).toNat + 4 ≤ 0x300000 := by decide
  obtain a0 : stackArg (withTable satState vs w) 0 = 64 := (withTable_below _ _ _ (hA 0 (by decide))).trans (by decide)
  obtain a1 : stackArg (withTable satState vs w) 1 = 0x2100 := (withTable_below _ _ _ (hA 1 (by decide))).trans (by decide)
  obtain a2 : stackArg (withTable satState vs w) 2 = 1 := (withTable_below _ _ _ (hA 2 (by decide))).trans (by decide)
  obtain a3 : stackArg (withTable satState vs w) 3 = 0x3100 := (withTable_below _ _ _ (hA 3 (by decide))).trans (by decide)
  obtain a4 : stackArg (withTable satState vs w) 4 = 1 := (withTable_below _ _ _ (hA 4 (by decide))).trans (by decide)
  obtain a5 : stackArg (withTable satState vs w) 5 = 0x3200 := (withTable_below _ _ _ (hA 5 (by decide))).trans (by decide)
  obtain a6 : stackArg (withTable satState vs w) 6 = 1 := (withTable_below _ _ _ (hA 6 (by decide))).trans (by decide)
  obtain a7 : stackArg (withTable satState vs w) 7 = 0x3300 := (withTable_below _ _ _ (hA 7 (by decide))).trans (by decide)
  obtain a8 : stackArg (withTable satState vs w) 8 = 1 := (withTable_below _ _ _ (hA 8 (by decide))).trans (by decide)
  obtain a9 : stackArg (withTable satState vs w) 9 = 0x3400 := (withTable_below _ _ _ (hA 9 (by decide))).trans (by decide)
  obtain a10 : stackArg (withTable satState vs w) 10 = 1 := (withTable_below _ _ _ (hA 10 (by decide))).trans (by decide)
  obtain a11 : stackArg (withTable satState vs w) 11 = 0x3500 := (withTable_below _ _ _ (hA 11 (by decide))).trans (by decide)
  obtain a12 : stackArg (withTable satState vs w) 12 = 1 := (withTable_below _ _ _ (hA 12 (by decide))).trans (by decide)
  obtain a13 : stackArg (withTable satState vs w) 13 = 0x3600 := (withTable_below _ _ _ (hA 13 (by decide))).trans (by decide)
  obtain a14 : stackArg (withTable satState vs w) 14 = 0 := (withTable_below _ _ _ (hA 14 (by decide))).trans (by decide)
  obtain a15 : stackArg (withTable satState vs w) 15 = 0x3700 := (withTable_below _ _ _ (hA 15 (by decide))).trans (by decide)
  obtain a16 : stackArg (withTable satState vs w) 16 = 64 := (withTable_below _ _ _ (hA 16 (by decide))).trans (by decide)
  obtain a17 : stackArg (withTable satState vs w) 17 = 0x10000 := (withTable_below _ _ _ (hA 17 (by decide))).trans (by decide)
  obtain a18 : stackArg (withTable satState vs w) 18 = 0x820 := (withTable_below _ _ _ (hA 18 (by decide))).trans (by decide)
  obtain a19 : stackArg (withTable satState vs w) 19 = 0x300000 := (withTable_below _ _ _ (hA 19 (by decide))).trans (by decide)
  obtain a20 : stackArg (withTable satState vs w) 20 = 0x300000 := (withTable_below _ _ _ (hA 20 (by decide))).trans (by decide)
  obtain e : stackArgAddr (withTable satState vs w) 0 = 0x8000 := show stackArgAddr satState 0 = _ by decide
  sig_pre [Spec.RsaOaep.decryptMdTablesContract, Spec.RsaOaep.decryptMdTablesSig, Spec.RsaOaep.decryptSig,
    Spec.MdHashTable.param, Spec.MdHashTable.wordCount, Spec.MdHashTable.fns, Abi.withTables, Sig.wordIndex,
    abi, argRegs, reduceClassify, Loc.val]
  simp only [String.reduceEq, ↓reduceIte, Option.map_some, Nat.reduceAdd, List.getD_cons_succ,
    List.getD_cons_zero, Option.some.injEq, exists_eq_left', a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, e]
  sig_pre [Spec.RsaOaep.decryptMdTablesContract, Spec.RsaOaep.decryptMdTablesSig, Spec.RsaOaep.decryptSig,
    Spec.MdHashTable.param, Spec.MdHashTable.wordCount, Spec.MdHashTable.fns, Abi.withTables, Sig.wordIndex,
    abi, argRegs, reduceClassify, Loc.val]
  sig_and_intros
  all_goals first
    | exact ⟨tableOf w, List.mem_map_of_mem hw, held_twL _ _ _ rfl⟩
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)
    | (rw [List.append_eq, List.append_eq, List.append_nil]; exact symsOf32_distinct2 hl)
    | (simp only [Spec.Rsa.lenValid]; decide)

/-! ## Decryption with the key's precomputed values -/

open VG.Proof.Rsa.PreKey (keyIn keyMem key_pre_of)
open VG.Proof.HashTable (putWs32 add4_toNat)

/-- The stack arguments of `satStateP`: the key (`keyMem`'s), an empty
label, a 64-byte ciphertext, a working space of 2080 words, both tables at
`0x300000`, and `pre` at `0x4800`. -/
def satArgsP : List Nat :=
  [64, 0x2100, 1, 0x4200, 32, 0x4300, 32, 0x4400, 32, 0x4500, 32, 0x4600, 32, 0x3600, 0, 0x3700, 64, 0x10000,
    0x820, 0x300000, 0x300000, 0x4800, 24]

/-- The memory of `satStateP`: the stack arguments from `0x8000`, and the
key. -/
def satMemP (a : Addr) : Byte :=
  let i := a.toNat
  bif Nat.ble 0x8000 i && Nat.blt i 0x805C then
    BitVec.ofNat 8 (satArgsP.getD ((i - 0x8000) / 4) 0 / 256 ^ ((i - 0x8000) % 4))
  else bif keyIn i then keyMem a else 0

/-- A state meeting the precomputed decryption's precondition but for the
tables: the key `keyMem` holds (a 512-bit modulus at `0x2000`, 256-bit
primes at `0x4200` and `0x4300` and `pre` at `0x4800`), one-byte `e`. -/
def satStateP : State where
  gpr r := match r with
    | .r0 => 0x1000 | .r1 => 64 | .r2 => 0x1100 | .r3 => 0x2000 | _ => 0
  sp := 0x8000
  n := false
  z := false
  c := false
  v := false
  mem := satMemP
  rd := [⟨0x2000, 64⟩, ⟨0x2100, 1⟩, ⟨0x4200, 32⟩, ⟨0x4300, 32⟩, ⟨0x4400, 32⟩, ⟨0x4500, 32⟩, ⟨0x4600, 32⟩,
    ⟨0x3600, 0⟩, ⟨0x3700, 64⟩, ⟨0x4800, 192⟩, ⟨0x300000, 44⟩, ⟨0x300000, 44⟩, ⟨0x8000, 92⟩]
  wr := [⟨0x1000, 64⟩, ⟨0x1100, 8⟩, ⟨0x10000, 2080 * 8⟩]

theorem satP_args : ∀ j < 23, stackArg satStateP j = BitVec.ofNat 32 (satArgsP.getD j 0) := by decide

/-- Below the words `putWs32` writes, a byte as before. -/
theorem putWs32_byte {m : Mem} {a : Addr} : ∀ {p : Addr} {ws : List (BitVec 64)}, a.toNat < p.toNat →
    p.toNat + 4 * ws.length < 2 ^ 64 → putWs32 m p ws a = m a
  | _, [], _, _ => rfl
  | p, w :: ws, h, hp => by
    simp only [List.length_cons] at hp
    obtain h4 := add4_toNat (p := p) (by omega_using [hp])
    simp only [putWs32]
    rw [putWs32_byte (by rw [h4]; omega_using [h]) (by rw [h4]; omega_using [hp])]
    obtain hne : ¬ (a - p).toNat < 32 / 8 := by
      rw [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega_using [h])]; omega_using [hp]
    simp only [Mem.writeW, Mem.write, hne, ↓reduceIte]

theorem satP_key (vs : List TVar) (w : TVar) :
    Spec.Rsa.privatePrecompute (Spec.Rsa.bytesAt (withTable satStateP vs w).mem 0x2000 64)
      (Spec.Rsa.bytesAt (withTable satStateP vs w).mem 0x4200 32)
      (Spec.Rsa.bytesAt (withTable satStateP vs w).mem 0x4300 32) =
    some (Spec.Rsa.wordsAt (withTable satStateP vs w).mem 0x4800 24) :=
  key_pre_of fun a ha => by
    obtain hk : a.toNat < 0x48C0 := by
      simp only [keyIn, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at ha; omega
    obtain h2 : (Nat.ble 0x8000 a.toNat && Nat.blt a.toNat 0x805C) = false := by
      rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, Nat.ble_eq] at h; omega
    show putWs32 satMemP 0x300000 (VG.Proof.HashTable.Arm.twL vs w) a = keyMem a
    rw [putWs32_byte (by show a.toNat < 0x300000; omega_using [hk]) (VG.Proof.HashTable.Arm.twL_room vs w)]
    show (bif _ then _ else _) = _
    rw [h2, Bool.cond_false, ha, Bool.cond_true]

theorem dec_satP {vs : List TVar} {w : TVar} (hw : w ∈ vs) (hl : (names vs).length < 2 ^ 24) :
    ∃ s, (specP (tables vs)).pre s := by
  refine ⟨withTable satStateP vs w, ?_⟩
  obtain hA : ∀ j < 23, (stackArgAddr satStateP j).toNat + 4 ≤ 0x300000 := by decide
  obtain hb : ∀ j < 23, stackArg (withTable satStateP vs w) j = BitVec.ofNat 32 (satArgsP.getD j 0) :=
    fun j hj => (withTable_below _ _ _ (hA j hj)).trans (satP_args j hj)
  obtain e : stackArgAddr (withTable satStateP vs w) 0 = 0x8000 := show stackArgAddr satStateP 0 = _ by decide
  sig_pre [Spec.RsaOaep.decryptPrecomputedMdTablesContract, Spec.RsaOaep.decryptPrecomputedMdTablesSig,
    Spec.RsaOaep.decryptSig, Spec.MdHashTable.param, Spec.MdHashTable.wordCount, Spec.MdHashTable.fns,
    Abi.withTables, Sig.wordIndex, abi, argRegs, reduceClassify, Loc.val]
  simp only [hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hb 3 (by decide), hb 4 (by decide),
    hb 5 (by decide), hb 6 (by decide), hb 7 (by decide), hb 8 (by decide), hb 9 (by decide), hb 10 (by decide),
    hb 11 (by decide), hb 12 (by decide), hb 13 (by decide), hb 14 (by decide), hb 15 (by decide),
    hb 16 (by decide), hb 17 (by decide), hb 18 (by decide), hb 19 (by decide), hb 20 (by decide),
    hb 21 (by decide), hb 22 (by decide), e, satArgsP]
  simp only [String.reduceEq, ↓reduceIte, Option.map_some, Nat.reduceAdd, List.getD_cons_succ,
    List.getD_cons_zero, Option.some.injEq, exists_eq_left']
  sig_pre [Spec.RsaOaep.decryptPrecomputedMdTablesContract, Spec.RsaOaep.decryptPrecomputedMdTablesSig,
    Spec.RsaOaep.decryptSig, Spec.MdHashTable.param, Spec.MdHashTable.wordCount, Spec.MdHashTable.fns,
    Abi.withTables, Sig.wordIndex, abi, argRegs, reduceClassify, Loc.val]
  sig_and_intros
  all_goals first
    | (show Spec.Rsa.privatePrecompute _ _ _ = _; exact satP_key vs w)
    | exact ⟨tableOf w, List.mem_map_of_mem hw, held_twL _ _ _ rfl⟩
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)
    | (rw [List.append_eq, List.append_eq, List.append_nil]; exact symsOf32_distinct2 hl)
    | (simp only [Spec.Rsa.lenValid]; decide)

end VG.Proof.RsaOaep.Arm.Dec

end

end

/-! ### `RsaOaep.Arm.EncVerified`, which only this module used -/

section

/-!
# RSAES-OAEP encryption with a precomputed public key on ARMv7: verified

The frames around the body (`wrap_ok`, `wrap_ct`) and the result as the
shared contract states it, for the label's hash function the one whose table
the stack argument 12 is and MGF1's the one whose table the stack argument
13 is (`tabFacts_entered`): `vg_rsa_oaep_encrypt_precomputed`, calling a
precomputed public operation `c`, with both hash functions any of the tables
of `vs`, is verified, given a state that meets the contract (`EncSat.lean`):
`encrypt_verified`.
-/

@[expose] public section

namespace VG.Proof.RsaOaep.Arm.Enc

open VG VG.Arm VG.Impl.RsaOaep.Arm VG.Proof.RsaPkcs1Sig.Arm VG.Proof.RsaPss.Arm VG.Proof.RsaOaep.Arm
open VG.Impl.RsaPss.Arm (frameBytes)
open VG.Proof.HashTable.Arm (TVar tables tableOf fnsOf names Coh held_tableOf hashAt_tableOf tabFacts_entered)

variable (vs : List TVar)

/-- The code, calling `c`, with both hash functions any of the tables of `vs`. -/
abbrev encryptCode (c : PdImpl) : Prog isa := encryptPrecomputed (fnsOf vs) c.name c.code

/-- The contract, with both hash functions each one of the tables of `vs`. -/
abbrev espec : Contract isa := spec (tables vs)

variable {vs}

/-- The public parameters for MGF1's table of `w` and the label's hash
function's of `w₁`, with their functions where `s'` has them. -/
abbrev epw (s s' : State) (w w₁ : TVar) : EP :=
  ep s (s'.syms w.g.H.initN) (s'.syms w.g.H.updN) (s'.syms w.g.H.finN)
    (TabFacts w.g.H (fnsOf vs) (stackArg s 13) (s'.syms w.g.H.initN) (s'.syms w.g.H.updN) (s'.syms w.g.H.finN))
    (s'.syms w₁.g.H.initN) (s'.syms w₁.g.H.updN) (s'.syms w₁.g.H.finN)
    (TabFacts w₁.g.H (fnsOf vs) (stackArg s 12) (s'.syms w₁.g.H.initN) (s'.syms w₁.g.H.updN)
      (s'.syms w₁.g.H.finN))

theorem spec_sp {s : State} (hs : (espec vs).pre s) : stackBytes ≤ s.sp.toNat := by
  enc_pre at hs
  exact hs.1

theorem fne_of {w : TVar} (hw : w ∈ vs) : (fnsOf vs).init ≠ [] ∧ (fnsOf vs).upd ≠ [] ∧ (fnsOf vs).fin ≠ [] := by
  have := List.ne_nil_of_mem hw
  simp only [fnsOf, ne_eq, List.map_eq_nil_iff]
  exact ⟨this, this, this⟩

/-- The entry state, for the tables of `w` at the stack argument 13 and `w₁`
at 12, with the functions where `s'` has them (`s'` has them where `s`
does). -/
theorem entered_state (hc : Coh vs) {s s' : State} (hs : (espec vs).pre s) {w w₁ : TVar} (hw : w ∈ vs)
    (hw₁ : w₁ ∈ vs) (hh : Abi.tableHeld 32 s.mem (State.addr (stackArg s 13)) (FnTable.words isa s (tableOf w)))
    (hhL : Abi.tableHeld 32 s.mem (State.addr (stackArg s 12)) (FnTable.words isa s (tableOf w₁)))
    (hsy : ∀ n ∈ names vs, s.syms n = s'.syms n) :
    Sy (S w₁.g (epw (vs := vs) s s' w w₁)) (entered frameBytes s) (entered frameBytes s) := by
  obtain ⟨-, -, hpw, hfitL, hfit⟩ := spec_tab hs
  obtain hpw' := hpw.sublist (List.sublist_append_left _ _)
  obtain hsp' : 56 + frameBytes ≤ s.sp.toNat := by have := spec_sp hs; simp only [stackBytes] at this; omega_using [this]
  obtain hHa := hashAt_tableOf hfitL (held_tableOf hfitL hhL).2.1
  obtain ok := (in_of_pre (ai := 0) (au := 0) (af := 0) (T := fun _ => True) (aiL := 0) (auL := 0) (afL := 0)
    (TL := fun _ => True) hs hHa trivial trivial).ok
  rw [ep_lay] at ok
  obtain hn := Proof.HashTable.Arm.mem_names hw
  obtain hnL := Proof.HashTable.Arm.mem_names hw₁
  obtain tf := tabFacts_entered ok hsp' (p := stackArg s 13) (by simp [ep]) hfit hc hpw' hw hh
  obtain tfL := tabFacts_entered ok hsp' (p := stackArg s 12) (by simp [ep]) hfitL hc hpw' hw₁ hhL
  rw [hsy _ hn.1, hsy _ hn.2.1, hsy _ hn.2.2] at tf
  rw [hsy _ hnL.1, hsy _ hnL.2.1, hsy _ hnL.2.2] at tfL
  obtain hi := in_of_pre (ai := s'.syms w.g.H.initN) (au := s'.syms w.g.H.updN) (af := s'.syms w.g.H.finN)
    (aiL := s'.syms w₁.g.H.initN) (auL := s'.syms w₁.g.H.updN) (afL := s'.syms w₁.g.H.finN) hs hHa tf tfL
  rw [w₁.g.glen] at hi
  exact ⟨⟨hi, ⟨hi.ok, hi.ok.sp, rfl, rfl, Frame.refl _ _⟩⟩, rfl⟩

theorem code_ok (hc : Coh vs) (c : PdImpl) {s : State} (hs : (espec vs).pre s) :
    WP isa (encryptCode vs c) s fun t => abiPreserved s t ∧ (espec vs).post s t := by
  obtain ⟨⟨T₁, hT₁, hhL⟩, ⟨T, hT, hh⟩, -, hfitL, hfit⟩ := spec_tab hs
  obtain ⟨w₁, hw₁, rfl⟩ := List.mem_map.mp hT₁
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hT
  obtain hidx := (held_tableOf hfit hh).2.1
  obtain hidxL := (held_tableOf hfitL hhL).2.1
  obtain st := entered_state hc hs hw hw₁ hh hhL (s' := s) fun _ _ => rfl
  have hin := st.1.1
  obtain hsp := spec_sp hs
  obtain hsp' : 56 + frameBytes ≤ s.sp.toNat := by simp only [stackBytes] at hsp; omega_using [hsp]
  refine WP.mono (wrap_ok (by decide) (by omega_using [hsp']) (W := ((epw (vs := vs) s s w w₁).lay w₁.g.H.D).W)
    (Q := fun r m => Res w₁.g w.g (epw (vs := vs) s s w w₁) (entered frameBytes s) m r) (fun r hr => ?_)
    (WP.mono ((body_vp w₁.g (epw (vs := vs) s s w w₁) w.g (fun _ x => x) (fun _ x => x) (fne_of hw) c).wp _ _ st)
      fun u hu => ⟨hu.1.1.2.frame, hu.1.2⟩)
    (hQ := fun _ m₁ m₂ hf hres hp => by
      have fit := hin.ok.fits (epw (vs := vs) s s w w₁).OUT (List.mem_append_right _ List.mem_cons_self)
      exact written_frame hf
        (released_apart (F := frameBytes) (A := 56) (argv := (epw (vs := vs) s s w w₁).argv)
          (ro := ((epw (vs := vs) s s w w₁).lay w₁.g.H.D).ro) (rw := ((epw (vs := vs) s s w w₁).lay w₁.g.H.D).rw)
          hin.ok hsp' (R := (epw (vs := vs) s s w w₁).OUT) (Or.inr (by simp)))
        (by change (epw (vs := vs) s s w w₁).OUT.len ≤ 2 ^ 64; omega_using [fit]) (hres hp)))
    fun t ⟨abi, res⟩ => ⟨abi, ?_⟩
  · rw [pushRegion_eq (F := frameBytes) (A := 56) (argv := (epw (vs := vs) s s w w₁).argv)
      (ro := ((epw (vs := vs) s s w w₁).lay w₁.g.H.D).ro) (rw := ((epw (vs := vs) s s w w₁).lay w₁.g.H.D).rw) hsp']
    exact hin.ok.push_apart r hr
  · sig_post [Spec.RsaOaep.encryptMdTablesContract, Spec.RsaOaep.encryptMdTablesSig,
      Spec.MdHashTable.param, Spec.MdHashTable.wordCount, Spec.MdHashTable.fns, Abi.withTables, Sig.wordIndex,
      abi, argRegs, reduceClassify, Loc.val]
    intro H G hH hG
    rw [show BitVec.setWidth 64 (stackArg s 12) = State.addr (stackArg s 12) from rfl, hashAt_tableOf hfitL hidxL,
      Option.some.injEq] at hH
    rw [show BitVec.setWidth 64 (stackArg s 13) = State.addr (stackArg s 13) from rfl, hashAt_tableOf hfit hidx,
      Option.some.injEq] at hG
    subst hH hG
    rw [BitVec.setWidth_append_eq_right]
    obtain ro := fun {R : Region} (hR : R ∈ ((epw (vs := vs) s s w w₁).lay w₁.g.H.D).ro) =>
      entered_ro (F := frameBytes) (A := 56) (argv := (epw (vs := vs) s s w w₁).argv)
        (rw := ((epw (vs := vs) s s w w₁).lay w₁.g.H.D).rw) hin.ok hsp' hR
    obtain hL : labB (epw (vs := vs) s s w w₁) (entered frameBytes s) =
        Spec.Rsa.bytesAt s.mem (State.addr (stackArg s 2)) (stackArg s 3).toNat :=
      ro (R := (epw (vs := vs) s s w w₁).LAB) (by simp)
    obtain hM : msgB (epw (vs := vs) s s w w₁) (entered frameBytes s) =
        Spec.Rsa.bytesAt s.mem (State.addr (stackArg s 4)) (stackArg s 5).toNat :=
      ro (R := (epw (vs := vs) s s w w₁).MSG) (by simp)
    obtain hS : seedB w₁.g (epw (vs := vs) s s w w₁) (entered frameBytes s) = Spec.Rsa.bytesAt s.mem
        (State.addr (stackArg s 6)) w₁.g.H.D := ro (R := (epw (vs := vs) s s w w₁).SEED w₁.g.H.D) (by simp)
    unfold Res at res
    rw [hL, hM, hS] at res
    rw [w₁.g.glen]
    exact res

theorem map_toNat_inj {w : Nat} {a b : List (BitVec w)} (hab : a.map (·.toNat) = b.map (·.toNat)) : a = b :=
  (List.map_inj_right (fun _ _ h => BitVec.toNat_inj.1 h)).1 hab

theorem code_ct (hc : Coh vs) (c : PdImpl) : ConstantTime isa (espec vs).pre (espec vs).pub (encryptCode vs c) := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂
  obtain ⟨⟨T₁, hT₁, hhL₁⟩, ⟨T, hT, hh₁⟩, -, -, -⟩ := spec_tab h₁
  obtain ⟨w₁, hw₁, rfl⟩ := List.mem_map.mp hT₁
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hT
  obtain hsp1 := spec_sp h₁
  sig_pub [Spec.RsaOaep.encryptMdTablesContract, Spec.RsaOaep.encryptMdTablesSig,
      Spec.MdHashTable.param, Spec.MdHashTable.wordCount, Spec.MdHashTable.fns, Abi.withTables, Sig.wordIndex,
      abi, argRegs, reduceClassify, Loc.val] at hp
  simp only [String.reduceEq, ↓reduceIte, Option.map_some, Nat.reduceAdd, List.getD_cons_succ,
    List.getD_cons_zero, Option.some.injEq] at hp
  obtain ⟨hsp, hsy, htabL, htab, hl, h0, h1, h2, h3, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
    a13⟩ := hp
  obtain hh₂ := (htab _ _ rfl rfl _ hT).mp hh₁
  obtain hhL₂ := (htabL _ _ rfl rfl _ hT₁).mp hhL₁
  obtain hsy' : ∀ n ∈ names vs, s₂.syms n = s₁.syms n := fun n hn =>
    (hsy n (List.mem_append_left _ hn)).symm
  obtain hep : epw (vs := vs) s₁ s₁ w w₁ = epw (vs := vs) s₂ s₁ w w₁ := by
    obtain ⟨hab, hw⟩ := List.append_inj hl (by simp [bytesAt_length, h3, a1])
    obtain ⟨hn, he⟩ := List.append_inj (map_toNat_inj hab) (by simp [bytesAt_length, h3])
    obtain hw' := map_toNat_inj hw
    simp only [ep]
    rw [hsp, h0, h2, h3, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13]
    rw [h2, h3] at hn
    rw [a0, a1] at he
    rw [a10, a11] at hw'
    rw [show State.addr (s₂.gpr .r2) = BitVec.setWidth 64 (s₂.gpr .r2) from rfl, hn,
      show State.addr (stackArg s₂ 0) = BitVec.setWidth 64 (stackArg s₂ 0) from rfl, he,
      show State.addr (stackArg s₂ 10) = BitVec.setWidth 64 (stackArg s₂ 10) from rfl, hw']
  refine (wrap_ct (F := frameBytes) (by decide) (P := fun a b => a = s₁ ∧ b = s₂)
    (fun a b hh => by rw [hh.1, hh.2]; exact hsp)
    (fun a b hh => by rw [hh.1]; simp only [stackBytes] at hsp1; omega_using [hsp1]) ?_
    s₁ s₂ t₁ t₂ s₁' s₂' ⟨rfl, rfl⟩ e₁ e₂).1
  refine (body_vp w₁.g (epw (vs := vs) s₁ s₁ w w₁) w.g (fun _ x => x) (fun _ x => x) (fne_of hw) c).ct.mono ?_
    fun _ _ _ => trivial
  rintro a b ⟨x, y, ⟨hx, hy⟩, ha, hb⟩
  rw [ha, hb, hx, hy]
  exact ⟨_, _, entered_state hc h₁ hw hw₁ hh₁ hhL₁ (s' := s₁) (fun _ _ => rfl),
    by rw [hep]; exact entered_state hc h₂ hw hw₁ hh₂ hhL₂ (s' := s₁) hsy'⟩

/-- `vg_rsa_oaep_encrypt_precomputed`, calling `c`, with both hash functions
any of the tables of `vs`, meets the shared contract (satisfiable,
`EncSat.lean`). -/
theorem encrypt_verified (hc : Coh vs) (hsat : ∃ s, (espec vs).pre s) (c : PdImpl) :
    Verified target (encryptCode vs c) (espec vs) :=
  ⟨fun _ hs => let ⟨t, s', he, hq⟩ := code_ok hc c hs; ⟨t, s', he, hq.1, hq.2⟩, code_ct hc c, hsat⟩

end VG.Proof.RsaOaep.Arm.Enc

end

end

/-! ### `RsaOaep.Arm.EncSat`, which only this module used -/

section

/-!
# RSAES-OAEP encryption with a precomputed public key on ARMv7: the contract is satisfiable

A state that meets `encryptMdTablesContract` (`encrypt_sat`), with both hash
functions the table of any `w` of `vs`: a modulus of 64 bytes, `e` of one
byte, an empty label and message, the seed of the hash function's digest
length, the working space it needs, the precomputed values' 16 words, the
stack arguments at `0x8000`, and the table, both arguments, at `0x300000`
(`withTable`).
-/

@[expose] public section

namespace VG.Proof.RsaOaep.Arm.Enc

open VG VG.Arm
open VG.Proof.HashTable.Arm (TVar tables tableOf names withTable withTable_held held_twL withTable_below hashAt_tableOf
  held_tableOf)
open VG.Proof.HashTable (symsOf32_distinct2)

/-- The state, for a seed of `D` bytes, but for the table. -/
def satState (D : Nat) : State where
  gpr r := match r with
    | .r0 => 0x1000 | .r1 => 64 | .r2 => 0x2000 | .r3 => 64 | _ => 0
  sp := 0x8000
  n := false
  z := false
  c := false
  v := false
  mem a := if a = 0x8001 then 0x21 else
    if a = 0x8004 then 1 else
    if a = 0x8009 then 0x30 else
    if a = 0x8011 then 0x31 else
    if a = 0x8019 then 0x32 else
    if a = 0x801c then BitVec.ofNat 8 D else
    if a = 0x8022 then 1 else
    if a = 0x8024 then 0x20 else
    if a = 0x8025 then 8 else
    if a = 0x8029 then 0x70 else
    if a = 0x802c then 0x10 else
    if a = 0x8032 then 0x30 else
    if a = 0x8036 then 0x30 else 0
  rd := [⟨0x2000, 64⟩, ⟨0x2100, 1⟩, ⟨0x3000, 0⟩, ⟨0x3100, 0⟩, ⟨0x3200, D⟩, ⟨0x7000, 128⟩, ⟨0x300000, 44⟩,
    ⟨0x300000, 44⟩, ⟨0x8000, 56⟩]
  wr := [⟨0x1000, 64⟩, ⟨0x10000, 2080 * 8⟩]

theorem encrypt_sat {vs : List TVar} {w : TVar} (hw : w ∈ vs) (hl : (names vs).length < 2 ^ 24) :
    ∃ s, (spec (tables vs)).pre s := by
  obtain hha : ∀ s : State, Spec.MdHashTable.hashAt 32 (withTable s vs w).mem (State.addr (0x300000 : BitVec 32)) =
      some w.g.G := fun s => hashAt_tableOf (by decide) (held_tableOf (by decide) (withTable_held s vs w)).2.1
  obtain hl' : w.g.G.len ∈ Impl.RsaOaep.Arm.lens := w.g.glen ▸ w.g.lens
  generalize hDd : w.g.G.len = D at hl'
  refine ⟨withTable (satState D) vs w, ?_⟩
  obtain hA : ∀ D ∈ Impl.RsaOaep.Arm.lens, ∀ j < 14, (stackArgAddr (satState D) j).toNat + 4 ≤ 0x300000 := by decide
  obtain hA' := hA D hl'
  obtain a0 : stackArg (withTable (satState D) vs w) 0 = 0x2100 :=
    (withTable_below _ _ _ (hA' 0 (by decide))).trans
      ((show ∀ D ∈ Impl.RsaOaep.Arm.lens, stackArg (satState D) 0 = 0x2100 by decide) D hl')
  obtain a1 : stackArg (withTable (satState D) vs w) 1 = 1 :=
    (withTable_below _ _ _ (hA' 1 (by decide))).trans
      ((show ∀ D ∈ Impl.RsaOaep.Arm.lens, stackArg (satState D) 1 = 1 by decide) D hl')
  obtain a2 : stackArg (withTable (satState D) vs w) 2 = 0x3000 :=
    (withTable_below _ _ _ (hA' 2 (by decide))).trans
      ((show ∀ D ∈ Impl.RsaOaep.Arm.lens, stackArg (satState D) 2 = 0x3000 by decide) D hl')
  obtain a3 : stackArg (withTable (satState D) vs w) 3 = 0 :=
    (withTable_below _ _ _ (hA' 3 (by decide))).trans
      ((show ∀ D ∈ Impl.RsaOaep.Arm.lens, stackArg (satState D) 3 = 0 by decide) D hl')
  obtain a4 : stackArg (withTable (satState D) vs w) 4 = 0x3100 :=
    (withTable_below _ _ _ (hA' 4 (by decide))).trans
      ((show ∀ D ∈ Impl.RsaOaep.Arm.lens, stackArg (satState D) 4 = 0x3100 by decide) D hl')
  obtain a5 : stackArg (withTable (satState D) vs w) 5 = 0 :=
    (withTable_below _ _ _ (hA' 5 (by decide))).trans
      ((show ∀ D ∈ Impl.RsaOaep.Arm.lens, stackArg (satState D) 5 = 0 by decide) D hl')
  obtain a6 : stackArg (withTable (satState D) vs w) 6 = 0x3200 :=
    (withTable_below _ _ _ (hA' 6 (by decide))).trans
      ((show ∀ D ∈ Impl.RsaOaep.Arm.lens, stackArg (satState D) 6 = 0x3200 by decide) D hl')
  obtain a7 : stackArg (withTable (satState D) vs w) 7 = BitVec.ofNat 32 D :=
    (withTable_below _ _ _ (hA' 7 (by decide))).trans
      ((show ∀ D ∈ Impl.RsaOaep.Arm.lens, stackArg (satState D) 7 = BitVec.ofNat 32 D by decide) D hl')
  obtain a8 : stackArg (withTable (satState D) vs w) 8 = 0x10000 :=
    (withTable_below _ _ _ (hA' 8 (by decide))).trans
      ((show ∀ D ∈ Impl.RsaOaep.Arm.lens, stackArg (satState D) 8 = 0x10000 by decide) D hl')
  obtain a9 : stackArg (withTable (satState D) vs w) 9 = 0x820 :=
    (withTable_below _ _ _ (hA' 9 (by decide))).trans
      ((show ∀ D ∈ Impl.RsaOaep.Arm.lens, stackArg (satState D) 9 = 0x820 by decide) D hl')
  obtain a10 : stackArg (withTable (satState D) vs w) 10 = 0x7000 :=
    (withTable_below _ _ _ (hA' 10 (by decide))).trans
      ((show ∀ D ∈ Impl.RsaOaep.Arm.lens, stackArg (satState D) 10 = 0x7000 by decide) D hl')
  obtain a11 : stackArg (withTable (satState D) vs w) 11 = 16 :=
    (withTable_below _ _ _ (hA' 11 (by decide))).trans
      ((show ∀ D ∈ Impl.RsaOaep.Arm.lens, stackArg (satState D) 11 = 16 by decide) D hl')
  obtain a12 : stackArg (withTable (satState D) vs w) 12 = 0x300000 :=
    (withTable_below _ _ _ (hA' 12 (by decide))).trans
      ((show ∀ D ∈ Impl.RsaOaep.Arm.lens, stackArg (satState D) 12 = 0x300000 by decide) D hl')
  obtain a13 : stackArg (withTable (satState D) vs w) 13 = 0x300000 :=
    (withTable_below _ _ _ (hA' 13 (by decide))).trans
      ((show ∀ D ∈ Impl.RsaOaep.Arm.lens, stackArg (satState D) 13 = 0x300000 by decide) D hl')
  have e : stackArgAddr (withTable (satState D) vs w) 0 = 0x8000 := rfl
  obtain hha' := hha (satState D)
  simp only [Impl.RsaOaep.Arm.lens, List.mem_cons, List.not_mem_nil, or_false] at hl'
  -- The precondition is evaluated once, for any `D`: only the conjuncts that mention `D` are split by it.
  sig_pre [Spec.RsaOaep.encryptMdTablesContract, Spec.RsaOaep.encryptMdTablesSig, Spec.RsaOaep.seedLenMdOk,
    Spec.MdHashTable.param, Spec.MdHashTable.wordCount, Spec.MdHashTable.fns, Abi.withTables, Sig.wordIndex,
    abi, argRegs, reduceClassify, Loc.val]
  simp only [String.reduceEq, ↓reduceIte, Option.map_some, Nat.reduceAdd, List.getD_cons_succ,
    List.getD_cons_zero, Option.some.injEq, exists_eq_left', a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11,
    a12, a13, e]
  sig_pre [Spec.RsaOaep.encryptMdTablesContract, Spec.RsaOaep.encryptMdTablesSig, Spec.RsaOaep.seedLenMdOk,
    Spec.MdHashTable.param, Spec.MdHashTable.wordCount, Spec.MdHashTable.fns, Abi.withTables, Sig.wordIndex,
    abi, argRegs, reduceClassify, Loc.val]
  sig_and_intros
  all_goals first
    | exact ⟨tableOf w, List.mem_map_of_mem hw, held_twL _ _ _ rfl⟩
    | with_reducible rfl
    | (rw [List.append_eq, List.append_eq, List.append_nil]; exact symsOf32_distinct2 hl)
    | (rcases hl' with rfl | rfl | rfl | rfl | rfl | rfl <;> first
        | rfl
        | decide
        | exact Region.disjoint_of_sep (by decide)
        | (intro H' hH'
           obtain rfl := Option.some.inj (hha'.symm.trans hH')
           rw [hDd]; rfl)
        | (simp only [Spec.Rsa.lenValid]; decide))

end VG.Proof.RsaOaep.Arm.Enc

end

end

/-!
# RSAES-OAEP on ARMv7: the instances emitted

What the registrations check of the hash functions whose tables a function
takes (`OK`), and the instances' proofs against the contracts the
registrations state, with both hash functions any of the tables: decryption
(`dec_ok`), decryption with the key's precomputed values (`decP_ok`) and
encryption (`enc_ok`).
-/

@[expose] public section

namespace VG.Proof.RsaOaep.Arm

open VG VG.Arm
open VG.Proof.HashTable.Arm (TVar tables names Coh)

/-- What the registrations check of the hash functions whose tables a
function takes: their functions of the same name have the same code, there
are not too many to give distinct addresses in the witnesses, and there is
one. -/
def OK (vs : List TVar) : Prop := Coh vs ∧ (names vs).length < 2 ^ 24 ∧ vs ≠ []

instance (vs : List TVar) : Decidable (OK vs) := by unfold OK; infer_instance

theorem OK.mem {vs : List TVar} (h : OK vs) : ∃ w, w ∈ vs := List.exists_mem_of_ne_nil _ h.2.2

/-- `vg_rsa_oaep_decrypt`, with the tables of `vs` and the private-key
operation over `c`. -/
theorem dec_ok (vs : List TVar) (hok : OK vs) (c : Proof.Rsa.Arm.CrtImpl) :
    Verified target (Dec.decCode vs c) (Dec.dspec vs) :=
  Dec.dec_verified hok.1 (let ⟨_, hw⟩ := hok.mem; Dec.dec_sat hw hok.2.1) c

/-- `vg_rsa_oaep_decrypt_precomputed`, with the tables of `vs` and
`vg_rsa_private_checked_precomputed` over `c`. -/
theorem decP_ok (vs : List TVar) (hok : OK vs) (c : Proof.Rsa.Arm.CrtImpl) :
    Verified target (Dec.decCodeP vs c) (Dec.dspecP vs) :=
  Dec.dec_verifiedP hok.1 (let ⟨_, hw⟩ := hok.mem; Dec.dec_satP hw hok.2.1) c

/-- `vg_rsa_oaep_encrypt_precomputed`, with the tables of `vs`, calling `c`. -/
theorem enc_ok (vs : List TVar) (hok : OK vs) (c : RsaPkcs1Sig.Arm.PdImpl) :
    Verified target (Enc.encryptCode vs c) (Enc.espec vs) :=
  Enc.encrypt_verified hok.1 (let ⟨_, hw⟩ := hok.mem; Enc.encrypt_sat hw hok.2.1) c

end VG.Proof.RsaOaep.Arm
