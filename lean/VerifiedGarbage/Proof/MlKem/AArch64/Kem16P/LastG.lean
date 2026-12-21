module

public import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.Last
public import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.GSlot
import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Result
import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Env
import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Reject
import VerifiedGarbage.Proof.MlKem.AArch64.Rej8Constants
import VerifiedGarbage.Proof.MlKem.AArch64.Noise.Cover
import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Output
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.Offset

/-!
# The singleton computing `G` and four PRF outputs

`Kem16P.lastG`: the singleton sampling entry `a`, `G(m ‖ H(ek))` in the third
state of its first main squeeze (`stepG_ok`), then `PRF₂(r, N₀)` and
`PRF₂(r, N₀ + 1)` in its third state and `PRF₂(r, N₀ + 2)` and `PRF₂(r, N₀ + 3)`
in its second (`bx_ok`), into the buffers from `B₀`. `lastTail_ok`: what
follows the main squeezes of a singleton, as `Last.lean`'s, from any start
that leaves the stream of entry `a`.
-/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.Kem16P
variable {sha3 : Impl.Sha3.AArch64.PairKernel}

open VG VG.AArch64 VG.Proof.MlKem VG.Spec.MlKem VG.Proof.MlKem.AArch64
open VG.Proof.Sha3.AArch64.Neon (PairAt pairR wordAddr outAddr)
open VG.Proof.Sha3.AArch64.Neon.X2 (callR)
open VG.Proof.MlKem.AArch64.Paired (rateR21 Rate21 Blocks blockAt streamR block_sub
  SingleContext fullWrites seedBytes)
open VG.Proof.MlKem.AArch64.Noise (rateR Rate128)
open VG.Proof.MlKem.AArch64.Hybrid (stepRegs blockAt_eq outAddr_eq in_scratch cov_scratch frame step3Writes)
open VG.Proof.Sha3.AArch64.Hybrid.X3 (stR)
open VG.Proof.Sha3 (iterF iterF_succ)
open VG.Spec.Sha3 (keccakF bytesAt stateAt)

/-- What the singleton leaves after its main squeezes, the stream of entry
`a` sampled. -/
structure TailPost (w16 : Bool) (B : List Byte) (p out : Addr) (s u t : State) : Prop where
  keep : Keep Paired.pairRegs s t
  frame : Frame (fullWrites p out u.sp) u.mem t.mem
  coeffs : CoeffsUpToW w16 t.mem out (sampleAfter [] (xofByte B) 280).length
    (Sample.cvW w16 (sampleAfter [] (xofByte B) 280)) (fun _ => 0)
  reduced : ReducedW (cw w16) t.mem out
  result : ((sampleAfter [] (xofByte B) 280).length = 256 ∧ sampleNTT 280 B = some (polyAtW (cw w16) t.mem out)) ∨
    ((sampleAfter [] (xofByte B) 280).length ≠ 256 ∧ sampleNTT 280 B = none)
  status : t.gpr .x24 = s.gpr .x24 &&& BitVec.ofNat 64 (if (sampleAfter [] (xofByte B) 280).length = 256 then 1 else 0)

/-- **The singleton after its main squeezes**: the constants, the rejection of
its stream, the fallback and the saved registers, from any start `s` to `u`
that leaves the stream of `B` at `p + 400`. -/
theorem lastTail_ok (L : Impl.MlKem.AArch64.KemLay) {w16 : Bool} {s u : State}
    {p seed out table : Addr} {sb ss a off : Nat} {B : List Byte}
    (hss : ss < 4096) (hsb : sb + 32 ≤ 32768) (h8 : sb % 8 = 0) (hoff : off < 65536)
    (hk : 0 < L.k) (hk256 : L.k ≤ 256)
    (hp : s.gpr .x27 + BitVec.ofNat 64 ss = p) (hseed : s.gpr .x27 + BitVec.ofNat 64 sb = seed)
    (hout : s.gpr .x27 + BitVec.ofNat 64 off = out)
    (hin : ∀ j < 4, InRegions (s.rd ++ s.wr) (seed + BitVec.ofNat 64 (8 * j)) 8)
    (hsep : (Region.mk seed 32).Disjoint ⟨p, 2048⟩)
    (hseedOut : (Region.mk seed 32).Disjoint (polyRegion out))
    (hstatus : s.gpr .x24 = 0 ∨ s.gpr .x24 = 1)
    (ku : Keep startBRegs s u) (svu : Noise.Saved p s u.mem) (u19 : u.gpr .x19 = p)
    (ctx : SingleContext p out table u) (ht : u.syms "VG_MLKEM_REJ_SHUFFLE" = table)
    (stream : ∀ i < 504, u.mem ((p + 400) + BitVec.ofNat 64 i) = xofByte B i)
    (seedEq : seedBytes u.mem seed a L.k = B) (hseedK : (Region.mk seed 32).Disjoint ⟨u.sp - 48, 48⟩) :
    WP isa (.seq (.block Impl.MlKem.AArch64.Rej8.rejConsts)
      (.seq (Impl.MlKem.AArch64.Paired.reject 400 off .x22 w16)
       (.seq (.ite (.zero .x .x22) (Paired.fullSampleCode sha3 sb ss off a L.k w16) (.block []))
        (.block (Impl.MlKem.AArch64.Paired.saved.zipIdx.reverse.map fun (r, i) =>
          .ldr .x r .x19 (1800 + 8 * i)))))) u
      (TailPost w16 B p out s u) := by
  refine WP.seq (WP.mono_syms (Rej8.constants_ok u (by
    rw [u19]; exact Noise.inScratch ctx.scratch (by decide) (by decide)))
    fun v ⟨kv, cv, mv, tv⟩ syv => ?_)
  obtain fv : Frame [⟨p + 1408, 8⟩] u.mem v.mem := by
    rw [mv, u19]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ 8)
  obtain fvBig : Frame (fullWrites p out u.sp) u.mem v.mem := fv.sub (by
    intro r hr; simp only [List.mem_singleton] at hr; subst r
    exact ⟨⟨p, 2048⟩, by simp [fullWrites], Offset.sub_base p (by decide)⟩)
  obtain ctv := ctx.frame kv.rd kv.wr kv.sp fvBig
  obtain v19 : v.gpr .x19 = p := (kv.get .x19).trans u19
  obtain v28 : v.gpr .x27 = s.gpr .x27 := (kv.get .x27).trans (ku.get .x27)
  obtain v16 : v.gpr .x16 = table := by rw [tv, syv, ht]
  obtain streamV : ∀ i < 504, v.mem ((p + 400) + BitVec.ofNat 64 i) = xofByte B i := by
    intro i hi
    obtain hd : ∀ r ∈ [Region.mk (p + 1408) 8], (Region.mk (p + 400) 504).Disjoint r := by
      intro r hr; simp only [List.mem_singleton] at hr; subst r
      exact Offset.disjoint p (d := 400) (e := 1408) (n := 504) (k := 8) (by decide) (by decide) (by decide)
    exact (fv.bytes hd (by change 504 ≤ 2 ^ 64; decide) hi).trans (stream i hi)
  obtain ready : Rej8.TableReady v out :=
    ⟨by rw [v16]; exact ctv.artifact, by rw [v16]; exact ctv.readable, by rw [v16]; exact ctv.tableOut⟩
  obtain env := Paired.rejection_envW (w16 := w16) (off := 400) (N := 168) (by decide) (by decide)
    ctv.scratch ctv.output ctv.apart streamV (fun _ hm => ready.read hm)
    (fun _ hm => ready.artifact.vector hm) (fun _ hm => ready.disjoint hm)
  obtain svv := svu.frame fv (by
    simp only [List.mem_singleton, forall_eq]
    exact Offset.disjoint p (by decide) (by decide) (by decide))
  refine WP.seq (WP.mono_syms (Paired.reject_ok v (by decide) hoff (by decide)
    (by rw [v19, v28, hout]; exact env) cv) fun w h syw => ?_)
  obtain fw : Frame [polyRegion out] v.mem w.mem := by rw [v28, hout] at h; exact h.frame
  obtain fwBig := fw.mono (rs' := fullWrites p out v.sp) (by simp [fullWrites])
  obtain svw := svv.frame fw (by
    simp only [List.mem_singleton, forall_eq]
    exact ctx.apart.sub_left (Offset.sub_base p (by decide)))
  obtain kw : Keep Paired.lastStartRegs s w := ((ku.trans kv).trans h.keep).mono (by
    simp [Paired.lastStartRegs, startBRegs, Paired.initRegs, stepRegs, Hybrid.clobbered,
      Paired.startRegs, Paired.squeezeRegs, Paired.blockRegs, VG.Proof.Sha3.AArch64.Neon.X2.volatile])
  obtain fuw : Frame (fullWrites p out u.sp) u.mem w.mem := fvBig.trans (by rw [← kv.sp]; exact fwBig)
  obtain ctw := ctv.frame h.keep.rd h.keep.wr h.keep.sp fwBig
  have wsp : w.sp = u.sp := h.keep.sp.trans kv.sp
  obtain w19 : w.gpr .x19 = p := (h.keep.get .x19).trans v19
  obtain coeffsW : Rej8.Scalar.CoeffsW w16 w.mem out (sampleAfter [] (xofByte B) 168) := by
    simpa only [v28, hout] using h.coeffs
  obtain seedW : seedBytes w.mem seed a L.k = B := by
    rw [← seedEq]
    unfold seedBytes
    rw [bytesAt_frame fuw (by
      intro r hr
      simp only [fullWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact hsep
      · exact hseedOut
      · exact hseedK) (by decide : 32 ≤ 2 ^ 64)]
  obtain branch : WP isa (.ite (.zero .x .x22) (Paired.fullSampleCode sha3 sb ss off a L.k w16) (.block [])) w
      (fun t => Keep Paired.pairWorkingRegs s t ∧ Frame (fullWrites p out u.sp) u.mem t.mem ∧ Noise.Saved p s t.mem ∧
        t.gpr .x19 = p ∧
        CoeffsUpToW w16 t.mem out (sampleAfter [] (xofByte B) 280).length
          (Sample.cvW w16 (sampleAfter [] (xofByte B) 280)) (fun _ => 0) ∧
        ReducedW (cw w16) t.mem out ∧
        t.gpr .x24 = s.gpr .x24 &&& BitVec.ofNat 64 (if (sampleAfter [] (xofByte B) 280).length = 256 then 1 else 0)) := by
    refine WP.ite (w.gpr .x22 == 0) (eval_zero _ _) (fun _ => ?_) (fun hz => ?_)
    · obtain w28 : w.gpr .x27 = s.gpr .x27 := (h.keep.get .x27).trans v28
      refine WP.mono (Paired.fullSampleCode_ok (sha3 := sha3) hss hsb h8 hoff hk hk256 w19
          (by rw [w28]; exact hp) (by rw [w28]; exact hseed) (by rw [w28]; exact hout)
          (by rw [kw.rd, kw.wr]; exact hin) ctw.scratch ctw.output
          hsep ctx.apart svw (by rw [syw, syv, ht]; exact ctw.artifact)
          (by rw [syw, syv, ht]; exact ctw.readable) (by rw [syw, syv, ht]; exact ctx.tableScratch)
          (by rw [syw, syv, ht]; exact ctx.tableOut) ctw.sp48 ctw.stkP
          (by rw [syw, syv, ht]; exact ctw.stkT)) fun t ht' => ?_
      refine ⟨(kw.trans ht'.keep).mono (by decide), fuw.trans (by rw [← wsp]; exact ht'.frame), ht'.saved, ht'.ptr, ?_,
        ht'.reduced, ?_⟩
      · rw [← seedW]; exact ht'.coeffs
      · rw [ht'.status, kw.get .x24, seedW]
    · have full : (sampleAfter [] (xofByte B) 168).length = 256 := by
        by_contra hh
        obtain he : w.gpr .x22 = 0 := BitVec.eq_of_toNat_eq (by rw [h.flagValue, ite_eq_right hh]; rfl)
        rw [he] at hz; contradiction
      obtain eqFull := sampleAfter_full full 280 (by decide : 168 ≤ 280)
      obtain cc := Paired.full_coeffs coeffsW full
      apply wp_nil
      refine ⟨kw.mono (by decide), fuw, svw, w19, ?_, Sample.reduced_of_coeffs cc, ?_⟩
      · rw [eqFull]; exact cc
      · rw [eqFull, ite_eq_left full, kw.get .x24]
        rcases hstatus with h | h <;> rw [h] <;> rfl
  refine WP.seq (WP.mono branch fun t ⟨kt, ft, svt, t19, ct, rt, st⟩ => ?_)
  refine WP.mono (Paired.restore_ok kt t19 svt (by rw [kt.wr, ← ku.wr]; exact ctx.scratch))
    fun v ⟨kv, mv, v24⟩ => ?_
  obtain coeffs : CoeffsUpToW w16 v.mem out (sampleAfter [] (xofByte B) 280).length
      (Sample.cvW w16 (sampleAfter [] (xofByte B) 280)) (fun _ => 0) := by
    rw [mv]; exact ct
  exact ⟨kv, by rw [mv]; exact ft, coeffs, by rw [mv]; exact rt,
    Paired.coeffs_sample_result coeffs, v24.trans st⟩

/-! ## The start: `G` and four PRF outputs -/

/-- What the singleton's start writes. -/
def gStartW (p st K B₀ sp : Addr) : List Region :=
  [⟨p, 2048⟩, stR st, frame sp, ⟨st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.HB, 32⟩, ⟨K, 32⟩,
    ⟨st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.RB, 32⟩, ⟨B₀, 672⟩]

/-- What it writes after `G`. -/
def gAfterW (p st B₀ sp : Addr) : List Region := [⟨p, 2048⟩, stR st, frame sp, ⟨B₀, 672⟩]

/-- What the squeezes after `G` write, finely. -/
def gBW (p st B₀ sp : Addr) : List Region :=
  [pairR p, streamR (p + 400), callR (p + 1536), stR st, frame sp, ⟨B₀, 672⟩]

/-- The singleton's memory: its scratch `p`, the third state at `st`, `H(ek)`
at `HB`, `m` at `MB`, the key at `K`, `r` at `RB` and the four buffers from `B₀`. -/
structure LayG (p st K B₀ : Addr) (s : State) : Prop where
  scratch : Covers [⟨p, 2048⟩] s.wr
  state : Covers [stR st] s.wr
  hb : Covers [⟨st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.HB, 32⟩] s.wr
  mb : Covers [⟨st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.MB, 32⟩] (s.rd ++ s.wr)
  kout : Covers [⟨K, 32⟩] s.wr
  rout : Covers [⟨st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.RB, 32⟩] s.wr
  bout : Covers [⟨B₀, 672⟩] s.wr
  sp : 128 ≤ s.sp.toNat
  dSP : (stR st).Disjoint ⟨p, 2048⟩
  fP : (frame s.sp).Disjoint ⟨p, 2048⟩
  fS : (frame s.sp).Disjoint (stR st)
  fK : (frame s.sp).Disjoint ⟨K, 32⟩
  fR : (frame s.sp).Disjoint ⟨st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.RB, 32⟩
  fB : (frame s.sp).Disjoint ⟨B₀, 672⟩
  dPH : (Region.mk p 2048).Disjoint ⟨st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.HB, 32⟩
  dPM : (Region.mk p 2048).Disjoint ⟨st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.MB, 32⟩
  dPK : (Region.mk p 2048).Disjoint ⟨K, 32⟩
  dPR : (Region.mk p 2048).Disjoint ⟨st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.RB, 32⟩
  dPB : (Region.mk p 2048).Disjoint ⟨B₀, 672⟩
  dSK : (stR st).Disjoint ⟨K, 32⟩
  dSR : (stR st).Disjoint ⟨st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.RB, 32⟩
  dSB : (stR st).Disjoint ⟨B₀, 672⟩
  dKR : (Region.mk K 32).Disjoint ⟨st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.RB, 32⟩
  dKB : (Region.mk K 32).Disjoint ⟨B₀, 672⟩
  dRB : (Region.mk (st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.RB) 32).Disjoint ⟨B₀, 672⟩

theorem LayG.frame {p st K B₀ : Addr} {s t : State} (h : LayG p st K B₀ s)
    (hr : t.rd = s.rd) (hw : t.wr = s.wr) (hs : t.sp = s.sp) : LayG p st K B₀ t := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.dSP, ?_, ?_, ?_, ?_, ?_, h.dPH, h.dPM, h.dPK, h.dPR, h.dPB,
    h.dSK, h.dSR, h.dSB, h.dKR, h.dKB, h.dRB⟩ <;> simp only [hr, hw, hs]
  exacts [h.scratch, h.state, h.hb, h.mb, h.kout, h.rout, h.bout, h.sp, h.fP, h.fS, h.fK, h.fR, h.fB]

theorem buf672_sub (B₀ : Addr) {k : Nat} (hk : k < 4) : Region.Sub (rateR21 (bufAt B₀ k)) ⟨B₀, 672⟩ :=
  Offset.sub_base B₀ (by omega_arith)

theorem buf672_sub128 (B₀ : Addr) {k : Nat} (hk : k < 4) : Region.Sub (rateR (bufAt B₀ k)) ⟨B₀, 672⟩ :=
  Offset.sub_base B₀ (by omega_arith)

theorem rate128_of21 {m : Mem} {p : Addr} {A : Spec.Sha3.State} (h : Rate21 m p A) : Rate128 m p A :=
  fun i hi => h i (by omega_arith)

/-- The main squeeze computing `G`'s memory. -/
theorem LayG.gLay {p st K B₀ : Addr} {s : State} (h : LayG p st K B₀ s) :
    GLay p (blockAt (p + 400) 0) (blockAt (p + 904) 0) st K s := by
  have ea : blockAt (p + 400) 0 = p + BitVec.ofNat 64 (400 + 168 * 0) := blockAt_eq p 400 0
  have eb : blockAt (p + 904) 0 = p + BitVec.ofNat 64 (904 + 168 * 0) := blockAt_eq p 904 0
  have sub : ∀ {o n : Nat}, o + n ≤ 2048 → Region.Sub ⟨p + BitVec.ofNat 64 o, n⟩ ⟨p, 2048⟩ :=
    fun h => Offset.sub_base p h
  have subP : Region.Sub (pairR p) ⟨p, 2048⟩ := Region.sub_prefix (by decide : 400 ≤ 2048)
  rw [ea, eb]
  refine ⟨?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
    cov_scratch (o := 904 + 168 * 0) (n := 168) h.scratch (by omega_arith), h.hb, h.mb, h.kout, h.rout,
    Offset.disjoint p (by omega_arith) (by omega_arith) (by omega_arith),
    Offset.base_disjoint p (by omega_arith) (by omega_arith), Offset.base_disjoint p (by omega_arith) (by omega_arith),
    (h.dSP.sub_right subP).symm, Offset.base_disjoint p (e := 1536) (n := 136) (by decide) (by decide),
    h.dPH.sub_left subP, h.dPM.sub_left subP, h.dPK.sub_left subP, h.dPR.sub_left subP,
    h.dSP.sub_right (sub (o := 1536) (n := 136) (by decide)), h.dSP.sub_right (sub (by omega_arith)),
    h.dSP.sub_right (sub (by omega_arith)), h.dSK,
    Offset.disjoint p (d := 1536) (n := 136) (by omega_arith) (by omega_arith) (by omega_arith),
    Offset.disjoint p (d := 1536) (n := 136) (by omega_arith) (by omega_arith) (by omega_arith),
    h.fP.sub_right (sub (o := 1536) (n := 136) (by decide)),
    (h.dPK.sub_left (sub (by omega_arith))).symm, (h.dPK.sub_left (sub (by omega_arith))).symm, h.dKR,
    (h.dPR.sub_left (sub (by omega_arith))).symm, (h.dPR.sub_left (sub (by omega_arith))).symm,
    h.sp, h.fP.sub_right subP⟩
  · refine Covers.cons ?_ (Covers.cons (Hybrid.covers_mono h.state (by simp)) (Covers.cons ?_ Covers.nil))
    · simpa only [BitVec.add_zero, pairR] using cov_scratch (o := 0) (n := 400) h.scratch (by decide)
    · exact cov_scratch (o := 1536) (n := 136) h.scratch (by decide)
  · exact Covers.right (cov_scratch h.scratch (o := 16 * i) (n := 16) (by omega_arith)) _ _
      ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩
  · rw [outAddr_eq]; exact in_scratch h.scratch (by omega_arith)
  · rw [outAddr_eq]; exact in_scratch h.scratch (by omega_arith)

/-- The memory of the main squeeze `j + 1` after `G`, its third state computing
buffer `j` and its second buffer `j + 2`. -/
theorem LayG.slotLay {p st K B₀ : Addr} {s : State} (h : LayG p st K B₀ s) {j : Nat} (hj : j < 2) :
    SlotLay p (blockAt (p + 400) (j + 1)) (bufAt B₀ (j + 2)) st
      (st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.RB) (bufAt B₀ j) s := by
  have ea : blockAt (p + 400) (j + 1) = p + BitVec.ofNat 64 (400 + 168 * (j + 1)) := blockAt_eq p 400 (j + 1)
  have sub : ∀ {o n : Nat}, o + n ≤ 2048 → Region.Sub ⟨p + BitVec.ofNat 64 o, n⟩ ⟨p, 2048⟩ :=
    fun h => Offset.sub_base p h
  have subP : Region.Sub (pairR p) ⟨p, 2048⟩ := Region.sub_prefix (by decide : 400 ≤ 2048)
  have bs := buf672_sub B₀ (k := j + 2) (by omega_arith)
  have bf := buf672_sub128 B₀ (k := j) (by omega_arith)
  rw [ea]
  refine ⟨?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, h.sp,
    (h.dPB.sub_left (sub (by omega_arith))).sub_right bs,
    Offset.base_disjoint p (by omega_arith) (by omega_arith), (h.dPB.sub_left subP).sub_right bs,
    (h.dSP.sub_right subP).symm, Offset.base_disjoint p (e := 1536) (n := 136) (by decide) (by decide),
    h.dSP.sub_right (sub (o := 1536) (n := 136) (by decide)), h.dSP.sub_right (sub (by omega_arith)),
    h.dSB.sub_right bs,
    Offset.disjoint p (d := 1536) (n := 136) (by omega_arith) (by omega_arith) (by omega_arith),
    (h.dPB.sub_left (sub (o := 1536) (n := 136) (by decide))).sub_right bs,
    h.fP.sub_right subP, h.fS, h.fP.sub_right (sub (o := 1536) (n := 136) (by decide)),
    Covers.right h.rout, h.dSR,
    (Covers.of_sub fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact ⟨_, List.mem_singleton_self _, 168 * j, rfl, by simp only [rateR]; omega_arith⟩).trans h.bout,
    h.dSB.sub_right bf, (h.dPB.sub_left (sub (by omega_arith))).sub_right bf,
    Offset.disjoint B₀ (by omega_arith) (by omega_arith) (by omega_arith),
    (h.dPB.sub_left subP).sub_right bf, h.dPR.sub_left (sub (o := 1536) (n := 136) (by decide)),
    (h.dPB.sub_left (sub (o := 1536) (n := 136) (by decide))).sub_right bf⟩
  · refine Covers.cons ?_ (Covers.cons (Hybrid.covers_mono h.state (by simp)) (Covers.cons ?_ Covers.nil))
    · simpa only [BitVec.add_zero, pairR] using cov_scratch (o := 0) (n := 400) h.scratch (by decide)
    · exact cov_scratch (o := 1536) (n := 136) h.scratch (by decide)
  · exact Covers.right (cov_scratch h.scratch (o := 16 * i) (n := 16) (by omega_arith)) _ _
      ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩
  · rw [outAddr_eq]; exact in_scratch h.scratch (by omega_arith)
  · show InRegions s.wr (B₀ + BitVec.ofNat 64 (168 * (j + 2)) + BitVec.ofNat 64 (8 * i)) 8
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact Hybrid.covers_in h.bout (by omega_arith : 168 * (j + 2) + 8 * i + 8 ≤ 672) (by decide)

/-- After main squeeze `j + 1` of the singleton, `G` in its first. -/
structure GInvB (initial : State) (p st B₀ : Addr) (A : Spec.Sha3.State) (N₀ j : Nat) (s : State) : Prop where
  keep : Keep stepRegs initial s
  pair : ∃ B, PairAt s.mem p (iterF (j + 1) A) B
  ptr : s.gpr .x19 = p
  pa : s.gpr .x20 = blockAt (p + 400) (j + 1)
  pb : s.gpr .x21 = bufAt B₀ (j + 2)
  frame : Frame (gBW p st B₀ initial.sp) initial.mem s.mem
  oa : Blocks s.mem (p + 400) (j + 1) A
  prf : ∀ k < j, Rate128 s.mem (bufAt B₀ k)
      (keccakF (Noise.seedState initial.mem (st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.RB) (N₀ + k))) ∧
    Rate128 s.mem (bufAt B₀ (k + 2))
      (keccakF (Noise.seedState initial.mem (st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.RB) (N₀ + k + 2)))

/-- `r` is apart from what the squeezes after `G` write. -/
theorem LayG.rW {p st K B₀ : Addr} {s : State} (h : LayG p st K B₀ s) :
    ∀ r ∈ gBW p st B₀ s.sp, (Region.mk (st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.RB) 32).Disjoint r := by
  have sub : ∀ {o n : Nat}, o + n ≤ 2048 → Region.Sub ⟨p + BitVec.ofNat 64 o, n⟩ ⟨p, 2048⟩ :=
    fun h => Offset.sub_base p h
  intro r hr; simp only [gBW, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (h.dPR.sub_left (Region.sub_prefix (by decide : 400 ≤ 2048))).symm
  · exact (h.dPR.sub_left (sub (o := 400) (n := 504) (by decide))).symm
  · exact (h.dPR.sub_left (sub (o := 1536) (n := 136) (by decide))).symm
  · exact h.dSR.symm
  · exact h.fR.symm
  · exact h.dRB

/-- **Main squeeze `j + 1` after `G`**: `PRF₂(r, N₀ + j)` in the third state
into buffer `j`, `PRF₂(r, N₀ + j + 2)` in the second into buffer `j + 2`. -/
theorem stepBX_ok (L : Impl.MlKem.AArch64.KemLay) {initial s : State} {p st K B₀ : Addr}
    {A : Spec.Sha3.State} {N₀ j N N' : Nat}
    (hNj : N = N₀ + j) (hN'j : N' = N₀ + j + 2) (hj : j < 2) (hN : N₀ + 3 < 256)
    (hbo : Impl.MlKem.AArch64.Kem16P.bufOff (Impl.MlKem.AArch64.KEM.TP L) (N₀ + 1) < 65536)
    (hl : LayG p st K B₀ initial) (h28 : initial.gpr .x27 = st)
    (hB : st + BitVec.ofNat 64 (Impl.MlKem.AArch64.Kem16P.bufOff (Impl.MlKem.AArch64.KEM.TP L) N₀) = B₀)
    (h : GInvB initial p st B₀ A N₀ j s) :
    WP isa (Impl.MlKem.AArch64.Kem16P.stepBX sha3 Impl.MlKem.AArch64.KEM.RB (Impl.MlKem.AArch64.KEM.TP L) N N') s
      (GInvB initial p st B₀ A N₀ (j + 1)) := by
  subst hNj hN'j
  obtain hls := hl.frame h.keep.rd h.keep.wr h.keep.sp
  obtain ⟨B, pair⟩ := h.pair
  obtain sub : ∀ {o n : Nat}, o + n ≤ 2048 → Region.Sub ⟨p + BitVec.ofNat 64 o, n⟩ ⟨p, 2048⟩ :=
    fun h => Offset.sub_base p h
  obtain subP : Region.Sub (pairR p) ⟨p, 2048⟩ := Region.sub_prefix (by decide : 400 ≤ 2048)
  obtain ea : blockAt (p + 400) (j + 1) = p + BitVec.ofNat 64 (400 + 168 * (j + 1)) := blockAt_eq p 400 (j + 1)
  obtain cP : Covers [pairR p] s.wr := by
    simpa only [BitVec.add_zero, pairR] using cov_scratch (o := 0) (n := 400) hls.scratch (by decide)
  obtain s28 : s.gpr .x27 = st := (h.keep.get .x27).trans h28
  refine WP.seq (WP.mono (reinitB_ok (N := N₀ + j + 2) (by omega_arith) h.ptr
    (by rw [s28]) pair cP (hls.dPR.sub_left subP) (Covers.right hls.rout))
    fun u ⟨ku, fu, pu⟩ => ?_)
  obtain hlu := hl.frame (ku.rd.trans h.keep.rd) (ku.wr.trans h.keep.wr) (ku.sp.trans h.keep.sp)
  obtain hB' : st + BitVec.ofNat 64 (Impl.MlKem.AArch64.Kem16P.bufOff (Impl.MlKem.AArch64.KEM.TP L) (N₀ + j)) =
      bufAt B₀ j := by
    rw [← hB]; simp only [bufAt, Impl.MlKem.AArch64.Kem16P.bufOff]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega_arith
  refine WP.mono (slotPrf_ok (sha3 := sha3) Impl.MlKem.AArch64.KEM.RB (Impl.MlKem.AArch64.KEM.TP L)
    (N := N₀ + j) (by omega_arith)
    (by simp only [Impl.MlKem.AArch64.Kem16P.bufOff] at hbo ⊢; omega_arith)
    ((ku.get .x19).trans h.ptr) ((ku.get .x20).trans h.pa) ((ku.get .x21).trans h.pb)
    ((ku.get .x27).trans s28) rfl (by decide) hB' pu (hlu.slotLay hj))
    fun t ⟨kt, ft, pt, at', bt, t20, t21, rt⟩ => ?_
  -- What the step wrote.
  obtain bs := buf672_sub B₀ (k := j + 2) (by omega_arith)
  obtain bf := buf672_sub128 B₀ (k := j) (by omega_arith)
  obtain sp_u : u.sp = initial.sp := ku.sp.trans h.keep.sp
  obtain fstep : Frame (step3Writes p (blockAt (p + 400) (j + 1)) (bufAt B₀ (j + 2)) st initial.sp ++
      [rateR (bufAt B₀ j)]) s.mem t.mem := by
    rw [← sp_u]; exact (fu.mono (by simp [step3Writes])).trans ft
  obtain fst : Frame (gBW p st B₀ initial.sp) s.mem t.mem := fstep.sub fun r hr => by
    simp only [step3Writes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl
    · exact ⟨pairR p, by simp [gBW], fun _ h => h⟩
    · exact ⟨streamR (p + 400), by simp [gBW], block_sub _ (by omega_arith)⟩
    · exact ⟨⟨B₀, 672⟩, by simp [gBW], bs⟩
    · exact ⟨callR (p + 1536), by simp [gBW], fun _ h => h⟩
    · exact ⟨stR st, by simp [gBW], fun _ h => h⟩
    · exact ⟨frame initial.sp, by simp [gBW], fun _ h => h⟩
    · exact ⟨⟨B₀, 672⟩, by simp [gBW], bf⟩
  obtain dW : ∀ r ∈ [pairR p], (Region.mk (st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.RB) 32).Disjoint r := by
    intro r hr; rw [List.mem_singleton.mp hr]; exact (hl.dPR.sub_left subP).symm
  obtain eS : ∀ n, Noise.seedState u.mem (st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.RB) n =
      Noise.seedState initial.mem (st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.RB) n := fun n =>
    (seedState_frame fu dW).trans (seedState_frame h.frame hl.rW)
  -- The old outputs.
  obtain oldBuf : ∀ {k : Nat}, k < 4 → k ≠ j → k ≠ j + 2 →
      ∀ r ∈ step3Writes p (blockAt (p + 400) (j + 1)) (bufAt B₀ (j + 2)) st initial.sp ++ [rateR (bufAt B₀ j)],
        (rateR (bufAt B₀ k)).Disjoint r := by
    intro k hk hkj hkj2 r hr
    obtain bk := buf672_sub128 B₀ hk
    simp only [step3Writes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl
    · exact (hl.dPB.symm.sub_left bk).sub_right subP
    · rw [ea]; exact (hl.dPB.symm.sub_left bk).sub_right (sub (by omega_arith))
    · exact Offset.disjoint B₀ (by omega_arith) (by omega_arith) (by omega_arith)
    · exact (hl.dPB.symm.sub_left bk).sub_right (sub (o := 1536) (n := 136) (by decide))
    · exact (hl.dSB.symm.sub_left bk)
    · exact (hl.fB.symm.sub_left bk)
    · exact Offset.disjoint B₀ (by omega_arith) (by omega_arith) (by omega_arith)
  refine ⟨(h.keep.trans (ku.trans kt)).mono
      (by simp [stepRegs, Hybrid.clobbered]),
    ⟨keccakF (Noise.seedState s.mem (st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.RB) (N₀ + j + 2)), ?_⟩,
    ?_, ?_, ?_, h.frame.trans fst, ?_, fun k hk => ?_⟩
  · simpa only [iterF_succ] using pt
  · rw [kt.get .x19 (by decide), ku.get .x19, h.ptr]
  · rw [t20]
    show (p + 400 + BitVec.ofNat 64 (168 * (j + 1))) + BitVec.ofNat 64 168 = p + 400 + BitVec.ofNat 64 (168 * (j + 1 + 1))
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 168 * (j + 1) + 168 = 168 * (j + 1 + 1) by omega_arith]
  · rw [t21]
    show (B₀ + BitVec.ofNat 64 (168 * (j + 2))) + BitVec.ofNat 64 168 = B₀ + BitVec.ofNat 64 (168 * (j + 1 + 2))
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 168 * (j + 2) + 168 = 168 * (j + 1 + 2) by omega_arith]
  · intro i hi
    by_cases he : i = j + 1
    · subst i; simpa only [iterF_succ] using at'
    · have hij : i < j + 1 := by omega_arith
      intro w hw
      obtain hc : (rateR21 (blockAt (p + 400) i)).Contains (outAddr (blockAt (p + 400) i) w) 8 :=
        Offset.contains_base _ (by omega_arith) (by omega_arith)
      rw [fstep.readW hc (by
          intro r hr
          simp only [step3Writes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl
          · exact (Offset.base_disjoint p (by decide) (by decide) |>.sub_right
              (block_sub (p + 400) (by omega_arith))).symm
          · exact Offset.disjoint (p + 400) (by omega_arith) (by omega_arith) (by omega_arith)
          · exact ((hl.dPB.sub_left (sub (o := 400) (n := 504) (by decide))).sub_left
              (block_sub (p + 400) (by omega_arith))).sub_right bs
          · exact ((Offset.disjoint p (d := 1536) (n := 136) (e := 400) (k := 504) (by decide) (by decide)
              (by decide)).sub_right (block_sub (p + 400) (by omega_arith))).symm
          · exact (hl.dSP.sub_right (sub (o := 400) (n := 504) (by decide))).symm.sub_left
              (block_sub (p + 400) (by omega_arith))
          · exact (hl.fP.sub_right (sub (o := 400) (n := 504) (by decide))).symm.sub_left
              (block_sub (p + 400) (by omega_arith))
          · exact ((hl.dPB.sub_left (sub (o := 400) (n := 504) (by decide))).sub_left
              (block_sub (p + 400) (by omega_arith))).sub_right bf) (by decide)]
      exact h.oa i hij w hw
  · by_cases he : k = j
    · subst k
      refine ⟨?_, ?_⟩
      · rw [← eS]; exact rt
      · rw [← eS, seedState_frame fu dW]; exact rate128_of21 bt
    · have hkj : k < j := by omega_arith
      obtain ⟨o1, o2⟩ := h.prf k hkj
      exact ⟨rate128_frame o1 fstep (oldBuf (by omega_arith) (by omega_arith) (by omega_arith)),
        rate128_frame o2 fstep (oldBuf (by omega_arith) (by omega_arith) (by omega_arith))⟩

/-- What the singleton's start leaves: its pair's stream, and `G` and four PRF
outputs from the memory `mG` right after `G`. -/
structure GStartPost (kk : Nat) (p seed st K B₀ : Addr) (a N₀ : Nat) (s t : State) : Prop where
  keep : Keep startBRegs s t
  frame : Frame (gStartW p st K B₀ s.sp) s.mem t.mem
  saved : Noise.Saved p s t.mem
  ptr : t.gpr .x19 = p
  oa : Blocks t.mem (p + 400) 3 (Paired.seedState s.mem seed a kk)
  g : ∃ mG : Mem, Frame (gStartW p st K B₀ s.sp) s.mem mG ∧ Frame (gAfterW p st B₀ s.sp) mG t.mem ∧
    bytesAt mG K 32 = (Spec.MlKem.G (bytesAt s.mem (st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.MB) 32 ++
      bytesAt s.mem st 32)).1 ∧
    bytesAt mG (st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.RB) 32 =
      (Spec.MlKem.G (bytesAt s.mem (st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.MB) 32 ++
        bytesAt s.mem st 32)).2 ∧
    ∀ k < 4, Rate128 t.mem (bufAt B₀ k)
      (keccakF (Noise.seedState mG (st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.RB) (N₀ + k)))

/-- **The singleton's start**: its initialization, `G` in its first main
squeeze and `PRF₂(r, N₀)`, …, `PRF₂(r, N₀ + 3)` in the next two, then `rest`. -/
theorem lastGStart_ok (L : Impl.MlKem.AArch64.KemLay) {s : State} {p seed st K B₀ : Addr} {sb ss a N₀ : Nat}
    {rest : Prog isa} {Q : State → Prop}
    (hN : N₀ + 3 < 256) (hbo : Impl.MlKem.AArch64.Kem16P.bufOff (Impl.MlKem.AArch64.KEM.TP L) (N₀ + 2) < 65536)
    (hss : ss < 65536) (hsb : sb + 32 ≤ 32768) (h8 : sb % 8 = 0)
    (h28 : s.gpr .x27 = st) (h26 : s.gpr .x26 = K)
    (hp : st + BitVec.ofNat 64 ss = p) (hseed : st + BitVec.ofNat 64 sb = seed)
    (hin : ∀ j < 4, InRegions (s.rd ++ s.wr) (seed + BitVec.ofNat 64 (8 * j)) 8)
    (hsep : (Region.mk seed 32).Disjoint ⟨p, 2048⟩) (hl : LayG p st K B₀ s)
    (hB : st + BitVec.ofNat 64 (Impl.MlKem.AArch64.Kem16P.bufOff (Impl.MlKem.AArch64.KEM.TP L) N₀) = B₀)
    (k : ∀ t, GStartPost L.k p seed st K B₀ a N₀ s t → t.syms = s.syms → WP isa rest t Q) :
    WP isa (.seq (.block (Impl.MlKem.AArch64.Paired.init sb ss a a L.k))
      (.seq (Impl.MlKem.AArch64.Kem16P.stepG sha3)
        (.seq (.seq (.block (Impl.MlKem.AArch64.ptrTo .x21 .x27
            (Impl.MlKem.AArch64.Kem16P.bufOff (Impl.MlKem.AArch64.KEM.TP L) (N₀ + 2))))
          (.seq (Impl.MlKem.AArch64.Kem16P.stepBX sha3 Impl.MlKem.AArch64.KEM.RB (Impl.MlKem.AArch64.KEM.TP L) N₀ (N₀ + 2))
            (Impl.MlKem.AArch64.Kem16P.stepBX sha3 Impl.MlKem.AArch64.KEM.RB (Impl.MlKem.AArch64.KEM.TP L) (N₀ + 1) (N₀ + 3))))
          rest))) s Q := by
  have iw {o l : Nat} (h : o + l ≤ 2048) := Noise.inScratch hl.scratch h (by decide)
  obtain sub : ∀ {o n : Nat}, o + n ≤ 2048 → Region.Sub ⟨p + BitVec.ofNat 64 o, n⟩ ⟨p, 2048⟩ :=
    fun h => Offset.sub_base p h
  obtain subP : Region.Sub (pairR p) ⟨p, 2048⟩ := Region.sub_prefix (by decide : 400 ≤ 2048)
  refine WP.seq (WP.mono_syms (Paired.init_ok (a := a) (b := a) (k := L.k) hss hsb h8 (by rw [h28]; exact hp)
    (by rw [h28]; exact hseed) hin
    (fun j hj => iw (by omega_arith)) (fun j hj => iw (by omega_arith))
    (hsep.sub_right (Offset.sub_base p (by decide)))
    (hsep.sub_right (Region.sub_prefix (by decide : 400 ≤ 2048)))
    (Offset.disjoint_base p (by decide) (by decide)))
    fun u ⟨ku, fu, sv, h19, h20, h21, _, pair⟩ syu => ?_)
  obtain hlu := hl.frame ku.rd ku.wr ku.sp
  obtain u28 : u.gpr .x27 = st := (ku.get .x27).trans h28
  -- What `G` reads, as the initialization left it.
  obtain dI : ∀ {x : Addr}, (Region.mk x 32).Disjoint ⟨p, 2048⟩ →
      ∀ r ∈ [Noise.savedR p, pairR p], (Region.mk x 32).Disjoint r := by
    intro x hx r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hx.sub_right (sub (o := 1800) (n := 48) (by decide))
    · exact hx.sub_right subP
  obtain eM : bytesAt u.mem (st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.MB) 32 =
      bytesAt s.mem (st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.MB) 32 :=
    bytesAt_frame fu (dI hl.dPM.symm) (by decide)
  obtain eH : bytesAt u.mem st 32 = bytesAt s.mem st 32 :=
    bytesAt_frame fu (dI (hl.dSP.sub_left (Region.sub_prefix (by decide : 32 ≤ 200)))) (by decide)
  refine WP.seq (WP.mono_syms (stepG_ok (sha3 := sha3) h19 (by rw [h20]; exact (BitVec.add_zero _).symm)
    (by rw [h21]; exact (BitVec.add_zero _).symm) u28 ((ku.get .x26).trans h26) (b := blockAt (p + 904) 0) (blockAt_eq p 904 0).symm pair hlu.gLay)
    fun v ⟨kv, fv, pv, av, v20, _, keyv, rv⟩ syv => ?_)
  rw [eM, eH] at keyv rv
  obtain v28 : v.gpr .x27 = st := (kv.get .x27).trans u28
  refine WP.seq (WP.seq (WP.mono_syms (wp_ptrTo' (d := .x21) (b := .x27)
    (Q := fun w => Only [.x21] v w ∧ w.gpr .x21 = v.gpr .x27 +
      BitVec.ofNat 64 (Impl.MlKem.AArch64.Kem16P.bufOff (Impl.MlKem.AArch64.KEM.TP L) (N₀ + 2)))
    (by decide) hbo fun w ow e21 => ⟨ow, e21⟩) fun w ⟨ow, e21⟩ syw => ?_))
  have mw : w.mem = v.mem := ow.mem
  obtain kw : Keep startBRegs s w := ((ku.trans kv).trans ow.keep).mono
    (by simp [startBRegs, Paired.initRegs, stepRegs, Hybrid.clobbered])
  obtain hlw := hl.frame kw.rd kw.wr kw.sp
  obtain w28 : w.gpr .x27 = st := (kw.get .x27).trans h28
  obtain h0 : GInvB w p st B₀ (Paired.seedState s.mem seed a L.k) N₀ 0 w := by
    refine ⟨Keep.refl _ _, by rw [mw]; exact pv, ?_, ?_, ?_, Frame.refl _ _, fun j hj => ?_,
      fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    · rw [ow.get .x19 (by decide), kv.get .x19 (by decide), h19]
    · rw [ow.get .x20 (by decide), v20]
      show (p + 400 + BitVec.ofNat 64 (168 * 0)) + BitVec.ofNat 64 168 = p + 400 + BitVec.ofNat 64 (168 * (0 + 1))
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    · rw [e21, v28, ← hB]; simp only [bufAt, Impl.MlKem.AArch64.Kem16P.bufOff]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg (fun n => st + BitVec.ofNat 64 n) (by omega_arith)
    · obtain rfl : j = 0 := by omega_arith
      rw [mw]; exact av
  obtain hbo1 : Impl.MlKem.AArch64.Kem16P.bufOff (Impl.MlKem.AArch64.KEM.TP L) (N₀ + 1) < 65536 := by
    simp only [Impl.MlKem.AArch64.Kem16P.bufOff] at hbo ⊢; omega_arith
  refine WP.seq (WP.mono_syms (stepBX_ok (sha3 := sha3) L (j := 0) (N := N₀) (N' := N₀ + 2) rfl rfl (by decide) hN hbo1
    hlw w28 hB h0) fun t1 h1 sy1 => ?_)
  refine WP.mono_syms (stepBX_ok (sha3 := sha3) L (j := 1) (N := N₀ + 1) (N' := N₀ + 3) rfl rfl (by decide) hN hbo1
    hlw w28 hB h1) fun t h2 sy2 => k t ?_ (sy2.trans (sy1.trans (syw.trans (syv.trans syu))))
  -- What the start wrote.
  have ea0 : blockAt (p + 400) 0 = p + BitVec.ofNat 64 (400 + 168 * 0) := blockAt_eq p 400 0
  have eb0 : blockAt (p + 904) 0 = p + BitVec.ofNat 64 (904 + 168 * 0) := blockAt_eq p 904 0
  obtain spw : w.sp = s.sp := kw.sp
  obtain spu : u.sp = s.sp := ku.sp
  obtain fsv : Frame (gStartW p st K B₀ s.sp) s.mem v.mem := by
    refine (fu.sub fun r hr => ?_).trans (fv.sub fun r hr => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨⟨p, 2048⟩, by simp [gStartW], sub (o := 1800) (n := 48) (by decide)⟩
      · exact ⟨⟨p, 2048⟩, by simp [gStartW], subP⟩
    · rw [spu] at hr
      simp only [gWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨_, by simp [gStartW], fun _ h => h⟩
      · exact ⟨_, by simp [gStartW], fun _ h => h⟩
      · exact ⟨⟨p, 2048⟩, by simp [gStartW], subP⟩
      · exact ⟨⟨p, 2048⟩, by simp [gStartW], sub (o := 1536) (n := 136) (by decide)⟩
      · exact ⟨_, by simp [gStartW], fun _ h => h⟩
      · exact ⟨⟨p, 2048⟩, by simp only [gStartW, List.mem_cons, true_or],
          by rw [ea0]; exact sub (o := 400 + 168 * 0) (n := 168) (by omega_arith)⟩
      · exact ⟨⟨p, 2048⟩, by simp only [gStartW, List.mem_cons, true_or],
          by rw [eb0]; exact sub (o := 904 + 168 * 0) (n := 168) (by omega_arith)⟩
      · exact ⟨_, by simp [gStartW], fun _ h => h⟩
      · exact ⟨_, by simp [gStartW], fun _ h => h⟩
  obtain fvt : Frame (gAfterW p st B₀ s.sp) v.mem t.mem := by
    rw [← mw, ← spw]
    refine h2.frame.sub fun r hr => ?_
    simp only [gBW, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨p, 2048⟩, by simp [gAfterW], subP⟩
    · exact ⟨⟨p, 2048⟩, by simp [gAfterW], sub (o := 400) (n := 504) (by decide)⟩
    · exact ⟨⟨p, 2048⟩, by simp [gAfterW], sub (o := 1536) (n := 136) (by decide)⟩
    · exact ⟨_, by simp [gAfterW], fun _ h => h⟩
    · exact ⟨_, by simp [gAfterW], fun _ h => h⟩
    · exact ⟨_, by simp [gAfterW], fun _ h => h⟩
  obtain dSv : ∀ r ∈ gWrites p (blockAt (p + 400) 0) (blockAt (p + 904) 0) st K u.sp, (Noise.savedR p).Disjoint r := by
    intro r hr
    rw [spu] at hr
    simp only [gWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hl.dPH.sub_left (sub (o := 1800) (n := 48) (by decide))
    · exact hl.dSP.symm.sub_left (sub (o := 1800) (n := 48) (by decide))
    · exact Offset.disjoint_base p (by decide) (by decide)
    · exact Offset.disjoint p (by decide) (by decide) (by decide)
    · exact hl.fP.symm.sub_left (sub (o := 1800) (n := 48) (by decide))
    · rw [ea0]; exact Offset.disjoint p (by omega_arith) (by omega_arith) (by omega_arith)
    · rw [eb0]; exact Offset.disjoint p (by omega_arith) (by omega_arith) (by omega_arith)
    · exact hl.dPK.sub_left (sub (o := 1800) (n := 48) (by decide))
    · exact hl.dPR.sub_left (sub (o := 1800) (n := 48) (by decide))
  obtain dSb : ∀ r ∈ gBW p st B₀ w.sp, (Noise.savedR p).Disjoint r := by
    intro r hr
    rw [spw] at hr
    simp only [gBW, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Offset.disjoint_base p (by decide) (by decide)
    · exact Offset.disjoint p (by decide) (by decide) (by decide)
    · exact Offset.disjoint p (by decide) (by decide) (by decide)
    · exact hl.dSP.symm.sub_left (sub (o := 1800) (n := 48) (by decide))
    · exact hl.fP.symm.sub_left (sub (o := 1800) (n := 48) (by decide))
    · exact hl.dPB.sub_left (sub (o := 1800) (n := 48) (by decide))
  refine ⟨kw.trans h2.keep |>.mono (by simp [startBRegs]), fsv.trans (fvt.mono fun r hr => by
      simp only [gAfterW, gStartW, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with h | h | h | h <;> simp only [h, true_or, or_true]), ?_, h2.ptr, ?_,
    ⟨v.mem, fsv, fvt, keyv, rv, fun j hj => ?_⟩⟩
  · exact (sv.frame fv dSv).frame (by rw [← mw]; exact h2.frame) dSb
  · exact h2.oa
  · rcases (by omega_arith : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · rw [← mw]; exact (h2.prf 0 (by decide)).1
    · rw [← mw]; exact (h2.prf 1 (by decide)).1
    · rw [← mw]; exact (h2.prf 0 (by decide)).2
    · have e := (h2.prf 1 (by decide)).2
      rw [show N₀ + 1 + 2 = N₀ + 3 by omega_arith, mw] at e
      exact e

/-! ## The singleton -/

/-- What the singleton leaves: entry `a` sampled from `B`, and `G` and four PRF
outputs from the memory `mG` right after `G`. -/
structure GPost (w16 : Bool) (B : List Byte) (p out st K B₀ : Addr) (N₀ : Nat) (s t : State) : Prop where
  keep : Keep Paired.pairRegs s t
  frame : Frame (gStartW p st K B₀ s.sp ++ [polyRegion out]) s.mem t.mem
  reduced : ReducedW (cw w16) t.mem out
  result : sampleNTT 280 B = none ∨ sampleNTT 280 B = some (polyAtW (cw w16) t.mem out)
  status : t.gpr .x24 = s.gpr .x24 &&& BitVec.ofNat 64 (if (sampleNTT 280 B).isSome then 1 else 0)
  g : ∃ mG : Mem, Frame (gStartW p st K B₀ s.sp) s.mem mG ∧
    Frame (gAfterW p st B₀ s.sp ++ [polyRegion out]) mG t.mem ∧
    bytesAt mG K 32 = (Spec.MlKem.G (bytesAt s.mem (st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.MB) 32 ++
      bytesAt s.mem st 32)).1 ∧
    bytesAt mG (st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.RB) 32 =
      (Spec.MlKem.G (bytesAt s.mem (st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.MB) 32 ++
        bytesAt s.mem st 32)).2 ∧
    ∀ k < 4, Rate128 t.mem (bufAt B₀ k)
      (keccakF (Noise.seedState mG (st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.RB) (N₀ + k)))

/-- **The singleton computing `G` and four PRF outputs.** -/
theorem lastG_ok (L : Impl.MlKem.AArch64.KemLay) {s : State} {p seed out table st K B₀ : Addr} {a N₀ : Nat}
    (hN : N₀ + 3 < 256) (hbo : Impl.MlKem.AArch64.Kem16P.bufOff (Impl.MlKem.AArch64.KEM.TP L) (N₀ + 2) < 65536)
    (hoff : Impl.MlKem.AArch64.KEM.AH + 1024 * a < 65536) (hk : 0 < L.k) (hk256 : L.k ≤ 256)
    (h28 : s.gpr .x27 = st) (h26 : s.gpr .x26 = K)
    (hp : st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.SS = p)
    (hseed : st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.SB = seed)
    (hout : st + BitVec.ofNat 64 (Impl.MlKem.AArch64.KEM.AH + 1024 * a) = out)
    (hin : ∀ j < 4, InRegions (s.rd ++ s.wr) (seed + BitVec.ofNat 64 (8 * j)) 8)
    (hsep : (Region.mk seed 32).Disjoint ⟨p, 2048⟩)
    (hseedOut : (Region.mk seed 32).Disjoint (polyRegion out))
    (hstatus : s.gpr .x24 = 0 ∨ s.gpr .x24 = 1)
    (ctx : SingleContext p out table s) (ht : s.syms "VG_MLKEM_REJ_SHUFFLE" = table)
    (hl : LayG p st K B₀ s)
    (tW : ∀ r ∈ gStartW p st K B₀ s.sp, (Region.mk table 4096).Disjoint r)
    (sW : ∀ r ∈ gStartW p st K B₀ s.sp, (Region.mk seed 32).Disjoint r)
    (hBO : (Region.mk B₀ 672).Disjoint (polyRegion out))
    (hB : st + BitVec.ofNat 64 (Impl.MlKem.AArch64.Kem16P.bufOff (Impl.MlKem.AArch64.KEM.TP L) N₀) = B₀)
    (hOF : (polyRegion out).Disjoint (frame s.sp)) :
    WP isa (Impl.MlKem.AArch64.Kem16P.lastG sha3 L a N₀) s
      (GPost true (seedBytes s.mem seed a L.k) p out st K B₀ N₀ s) := by
  simp only [Impl.MlKem.AArch64.Kem16P.lastG, Impl.MlKem.AArch64.seqs, Paired.fullSample_eq,
    Bool.false_eq_true, ↓reduceIte]
  refine lastGStart_ok (sha3 := sha3) L hN hbo (by decide) (by decide) (by decide) h28 h26 hp hseed hin hsep hl hB
    fun u hu syu => ?_
  have kk : Region.Sub ⟨s.sp - 48, 48⟩ (frame s.sp) :=
    below_sub (sp := s.sp) (a := 48) (b := 128) (by decide) (by decide)
  have fF : frame s.sp ∈ gStartW p st K B₀ s.sp := by simp [gStartW]
  obtain ctxu : SingleContext p out table u :=
    ⟨by rw [hu.keep.wr]; exact ctx.scratch, by rw [hu.keep.wr]; exact ctx.output, ctx.apart,
      ctx.artifact.frame hu.frame tW, by rw [hu.keep.rd, hu.keep.wr]; exact ctx.readable,
      ctx.tableScratch, ctx.tableOut, by rw [hu.keep.sp]; omega_using [hl.sp],
      by rw [hu.keep.sp]; exact (hl.fP.sub_left kk).symm, by rw [hu.keep.sp]; exact hOF.sub_right kk,
      by rw [hu.keep.sp]; exact (tW _ fF).sub_right kk⟩
  obtain seedEq : seedBytes u.mem seed a L.k = seedBytes s.mem seed a L.k := by
    unfold seedBytes; rw [bytesAt_frame hu.frame sW (by decide)]
  refine WP.mono (lastTail_ok (sha3 := sha3) L (w16 := true) (by decide) (by decide) (by decide) hoff hk hk256
    (by rw [h28]; exact hp) (by rw [h28]; exact hseed) (by rw [h28]; exact hout) hin hsep hseedOut hstatus
    hu.keep hu.saved hu.ptr ctxu (by rw [syu]; exact ht) (fun i hi => hu.oa.xof hk hk256 hi) seedEq
    (by rw [hu.keep.sp]; exact (sW _ fF).sub_right kk))
    fun t h => ?_
  have hf := h.frame
  rw [hu.keep.sp] at hf
  obtain ⟨mG, f1, f2, key, r, prf⟩ := hu.g
  obtain fW : ∀ r ∈ fullWrites p out s.sp, ∃ r' ∈ gAfterW p st B₀ s.sp ++ [polyRegion out], Region.Sub r r' := by
    intro r hr
    simp only [fullWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨_, by simp [gAfterW], fun _ h => h⟩
    · exact ⟨_, by simp [gAfterW], fun _ h => h⟩
    · exact ⟨frame s.sp, by simp [gAfterW], kk⟩
  refine ⟨h.keep, ?_, h.reduced, ?_, ?_, ⟨mG, f1, f2.mono (fun r hr => List.mem_append_left _ hr) |>.trans
    (hf.sub fW), key, r, fun k hk => rate128_frame (prf k hk) hf fun r hr => ?_⟩⟩
  · refine (hu.frame.mono fun r hr => List.mem_append_left _ hr).trans (hf.sub fun r hr => ?_)
    simp only [fullWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨_, by simp [gStartW], fun _ h => h⟩
    · exact ⟨_, by simp [gStartW], fun _ h => h⟩
    · exact ⟨frame s.sp, by simp [gStartW], kk⟩
  · rcases h.result with ⟨_, hr⟩ | ⟨_, hr⟩; exact Or.inr hr; exact Or.inl hr
  · rw [h.status]
    rcases h.result with ⟨hl', hr⟩ | ⟨hl', hr⟩ <;> simp [hl', hr]
  · obtain bk := buf672_sub128 B₀ hk
    simp only [fullWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact hl.dPB.symm.sub_left bk
    · exact hBO.sub_left bk
    · exact (hl.fB.symm.sub_left bk).sub_right kk

end VG.Proof.MlKem.AArch64.Kem16P
