module

public import VerifiedGarbage.Impl.Ed448.Arm.SignCached
public import VerifiedGarbage.Proof.Ed25519.Arm.Whole.Wrap
public import VerifiedGarbage.Proof.Ed448.Arm.BaseLit
public import VerifiedGarbage.Proof.Ed448.Arm.PublicKey.Base
public import VerifiedGarbage.Proof.Ed448.Arm.ScalarLit
public import VerifiedGarbage.Proof.Ed448.Arm.ScalarVerified
public import VerifiedGarbage.Proof.Ed448.Arm.Shake.CT
public import VerifiedGarbage.Proof.Ed448.Arm.Shake.Header
public import VerifiedGarbage.Proof.Ed448.Arm.SignCached.Layout
public import VerifiedGarbage.Proof.Ed448.CombRef
public import VerifiedGarbage.Proof.Framework.Arm.Contract
public import VerifiedGarbage.Proof.Framework.Arm.ViaSlot
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.TaintSum
public import VerifiedGarbage.TCB.Registration
import VerifiedGarbage.Proof.Framework.Arm.StackScratchConsts
import VerifiedGarbage.Proof.Ed25519.Arm.Whole.BlocksCT
import VerifiedGarbage.Proof.Ed25519.Arm.Whole.EntryCT
import VerifiedGarbage.Proof.Ed25519.Arm.Whole.Wipe
import VerifiedGarbage.Proof.Ed25519.Arm.Whole.WrapCT
import VerifiedGarbage.Proof.Ed448.Arm.BaseEncode
import VerifiedGarbage.Proof.Ed448.Arm.PublicKey.Hash
import VerifiedGarbage.Proof.Ed448.Signing
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.Lit
import VerifiedGarbage.Proof.Framework.Arm.Reduce
import VerifiedGarbage.Proof.Framework.Arm.RegUpd
import VerifiedGarbage.Proof.Framework.Arm.RelCT
import VerifiedGarbage.Proof.Framework.Bswap
import VerifiedGarbage.Proof.Framework.NativeTaintCore
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.OffsetBelow
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.SigEval
import VerifiedGarbage.Proof.Sha256.Stream
import VerifiedGarbage.Proof.Sha3.Arm.Stream.Pad
import VerifiedGarbage.Proof.X25519.Arm.Pass
import VerifiedGarbage.Proof.X448.Arm.Carry
import VerifiedGarbage.Proof.X448.Arm.Copy
import VerifiedGarbage.Proof.X448.Arm.Counters
import VerifiedGarbage.Proof.X448.Arm.Decode
import VerifiedGarbage.Proof.X448.Arm.DecodeAll
import VerifiedGarbage.Proof.Framework.Semantics
import VerifiedGarbage.Proof.X448.Arm.Mem
import VerifiedGarbage.Proof.X448.Arm.Finish
import VerifiedGarbage.Proof.X448.Arm.Init
import VerifiedGarbage.Proof.X448.Arm.Initial
import VerifiedGarbage.Proof.X448.Arm.MulLoop
import VerifiedGarbage.Proof.X448.Arm.Normalize
import VerifiedGarbage.Proof.X448.Arm.RowPass
import VerifiedGarbage.Proof.X448.Arm.Setup
import VerifiedGarbage.Proof.X448.Arm.Step
import VerifiedGarbage.Proof.X448.Bytes


/-!
# Ed448 signing with a cached public key on ARMv7: the hashes

`hdr_step`: the first ten bytes of `dom4(0, C)` at `HDR`. `seed_step`:
`SHAKE256(seed, 114)` at `S`, and `prune_step`: its first half pruned in
place. `nonce_step` and `chal_step`: `SHAKE256(dom4(0, C) ‖ prefix ‖ M)` and
`SHAKE256(dom4(0, C) ‖ R ‖ A ‖ M)` at `HASH`, the prefix at `K` and `R` the
first half of `out`. Each states what it may write (`W ex`: the outgoing
stack arguments, the regions `ex`, the state and the working space).
-/

@[expose] public section

namespace VG.Proof.Ed448.Arm.SignCached

open VG VG.Arm VG.Impl.Ed448.Arm.SignCached VG.Impl.Ed448.Arm.Shake VG.Impl.Ed25519.Arm.Whole
open VG.Spec.Sha3 (stateAt)
open VG.Proof.Ed25519.Arm (Whole.Ctx Whole.FR Whole.Within)
open VG.Proof.Ed448.Arm.Shake (Slot valid Kit Args argVal kWr kArgs sqzWr ScrAt DataOk hdrBytes valid_const
  valid_frame frame_bytes frame_within hdr_len dom4_eq)

variable {L : Lay} {g : Reg → BitVec 32} {m₀ : Mem} {t : State}

theorem scr_at (L : Lay) : ScrAt 12 L.value SC L.scr := ⟨by decide, rfl⟩

/-! ## What the steps write -/

/-- The outgoing stack arguments, `ex`, the state and the working space. -/
abbrev W (L : Lay) (ex : List Region) : List Region := kArgs L.E 8 :: ex ++ kWr L.scr

theorem Away.bytes {D : Region} (h : Away L D) {ex : List Region} (hx : ∀ r ∈ ex, D.Disjoint r)
    {m m' : Mem} (hf : Frame (W L ex) m m') (hn : D.len ≤ 2 ^ 64) :
    Spec.Ed448.bytesAt m' D.base D.len = Spec.Ed448.bytesAt m D.base D.len := by
  refine frame_bytes hf (fun r hr => ?_) hn
  rcases List.mem_cons.mp hr with rfl | hr
  · exact h.args.symm
  rcases List.mem_append.mp hr with hr | hr
  · exact hx r hr
  · exact h.kwr r hr

theorem W.zero {ex : List Region} {m m' : Mem} (h : Frame [⟨State.addr L.scr, 200⟩] m m') : Frame (W L ex) m m' :=
  h.mono fun r hr => by
    rw [List.mem_singleton.mp hr]
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (by simp [kWr]))

theorem W.abs {ex : List Region} {m m' : Mem} (h : Frame (kArgs L.E 8 :: kWr L.scr) m m') : Frame (W L ex) m m' :=
  h.mono fun r hr => by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ hr)

theorem W.sqz {ex : List Region} {d : Nat} (hd : L.fr d 114 ∈ ex) {m m' : Mem}
    (h : Frame (kArgs L.E 8 :: sqzWr L.E L.scr d) m m') : Frame (W L ex) m m' :=
  h.mono fun r hr => by
    simp only [sqzWr, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (by simp [kWr]))
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ hd)
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (by simp [kWr]))

/-! ## Absorptions, in this layout -/

/-- Data in an input. -/
theorem Lay.Ok.input_data (hL : L.Ok) {R D : Region} (hR : R ∈ L.inputs) (hw : Whole.Within D R) :
    DataOk L.E L.inputs L.outputs D ∧ Away L D :=
  let h := hL.kit.data_input hR hw
  ⟨.inr ⟨R, List.mem_append_left _ hR, hw⟩, h.2, h.1⟩

theorem first_abs (hc : Ctx L g m₀ t) (hL : L.Ok) (ha : Arguments L m₀) {src len : Value}
    (vs : valid 12 src) (vl : valid 12 len) {P : BitVec 32} {N : Nat} (hP : argVal L.E L.value src = P)
    (hN : (argVal L.E L.value len).toNat = N) (hcov : DataOk L.E L.inputs L.outputs ⟨State.addr P, N⟩)
    (hd : Away L ⟨State.addr P, N⟩) (hfit : P.toNat + N ≤ 2 ^ 32)
    (hr : Spec.Sha3.Repr t.mem (State.addr L.scr) 136 []) :
    WP isa (absorb (firstArgs SC src len)) t fun v => Ctx L g m₀ v ∧
      Frame (kArgs L.E 8 :: kWr L.scr) t.mem v.mem ∧
      Spec.Sha3.Repr v.mem (State.addr L.scr) 136 (Spec.Ed448.bytesAt t.mem (State.addr P) N) ∧
      v.gpr .r0 = BitVec.ofNat 32 (N % 136) :=
  hL.kit.firstAt hc ha (scr_at L) vs vl hP hN hcov hd.kwr hd.args hfit hr

theorem next_abs (hc : Ctx L g m₀ t) (hL : L.Ok) (ha : Arguments L m₀) {src len : Value}
    (vs : valid 12 src) (vl : valid 12 len) {P : BitVec 32} {N : Nat} (hP : argVal L.E L.value src = P)
    (hN : (argVal L.E L.value len).toNat = N) (hcov : DataOk L.E L.inputs L.outputs ⟨State.addr P, N⟩)
    (hd : Away L ⟨State.addr P, N⟩) (hfit : P.toNat + N ≤ 2 ^ 32)
    {msg : List Byte} (hr : Spec.Sha3.Repr t.mem (State.addr L.scr) 136 msg)
    (hpos : t.gpr .r0 = BitVec.ofNat 32 (msg.length % 136)) :
    WP isa (absorb (nextArgs SC src len)) t fun v => Ctx L g m₀ v ∧
      Frame (kArgs L.E 8 :: kWr L.scr) t.mem v.mem ∧
      Spec.Sha3.Repr v.mem (State.addr L.scr) 136 (msg ++ Spec.Ed448.bytesAt t.mem (State.addr P) N) ∧
      v.gpr .r0 = BitVec.ofNat 32 ((msg ++ Spec.Ed448.bytesAt t.mem (State.addr P) N).length % 136) :=
  hL.kit.nextAt hc ha (scr_at L) vs vl hP hN hcov hd.kwr hd.args hfit hr hpos

/-! ## The header -/

theorem hdr_step (hc : Ctx L g m₀ t) (hL : L.Ok) (ha : Arguments L m₀) :
    WP isa (.block (hdrAt 4 HDR)) t fun u => Ctx L g m₀ u ∧
      Spec.Ed448.bytesAt u.mem (State.addr L.E + BitVec.ofNat 64 HDR) 10 = hdrBytes L.ctxLen :=
  WP.mono (hL.kit.hdr_ok hc ha (j := 4) (by decide) hL.cl (by decide)) fun _ ⟨hu, _, hb⟩ => ⟨hu, hb⟩

/-! ## `SHAKE256(seed, 114)`, and `s` -/

theorem seed_step (hc : Ctx L g m₀ t) (hL : L.Ok) (ha : Arguments L m₀) :
    WP isa seedHash t fun u => Ctx L g m₀ u ∧ Frame (W L [L.fr S 114]) t.mem u.mem ∧
      Spec.Ed448.bytesAt u.mem (State.addr L.E + BitVec.ofNat 64 S) 114 =
        Spec.Sha3.shake256 (Spec.Ed448.bytesAt m₀ (State.addr L.seed) 57) 114 := by
  have hk := hL.kit
  obtain hw : Whole.Within ⟨State.addr L.seed, 57⟩ L.SEED := ⟨0, (BitVec.add_zero _).symm, by simp⟩
  obtain hR : L.SEED ∈ L.inputs := by simp [Lay.inputs]
  obtain ⟨hcov, hd⟩ := hL.input_data hR hw
  unfold seedHash
  refine WP.seq (WP.mono (hk.zero_ok hc ha (scr_at L)) fun t1 ⟨hc1, hz, hf1⟩ => ?_)
  refine WP.seq (WP.mono (first_abs hc1 hL ha (src := .caller 1 0) (len := .const 57) (P := L.seed) (N := 57)
    ⟨by decide, by decide⟩ (valid_const (by decide)) (by simp [argVal, Lay.value]) rfl hcov hd hL.ne
    (PublicKey.repr_nil hz))
    fun t2 ⟨hc2, hf2, hr2, hp2⟩ => ?_)
  refine WP.seq (WP.mono (hk.pad_step hc2 ha (scr_at L) hr2 (by rw [hp2]; simp [Spec.Ed448.bytesAt]))
    fun t3 ⟨hc3, hf3, hs3⟩ => ?_)
  refine WP.mono (hk.sqz_step hc3 ha (scr_at L) (d := S) (by decide) (by decide)) fun u ⟨hu, hf4, hb⟩ =>
    ⟨hu, ((W.zero hf1).trans (W.abs hf2)).trans ((W.abs hf3).trans (W.sqz (by simp) hf4)), ?_⟩
  obtain e := hk.input_bytes hc1 hR hw (by change 57 ≤ 2 ^ 64; decide)
  simp only at e
  rw [hb, hs3, ← PublicKey.shake256_eq, e]

theorem prune_step (hc : Ctx L g m₀ t) (hL : L.Ok) :
    WP isa prune t fun u => Ctx L g m₀ u ∧ Frame [L.fr S 57] t.mem u.mem ∧
      Spec.Ed448.decodeLE (Spec.Ed448.bytesAt u.mem (State.addr L.E + BitVec.ofNat 64 S) 57) =
        Spec.Ed448.prune (Spec.Ed448.bytesAt t.mem (State.addr L.E + BitVec.ofNat 64 S) 114) := by
  unfold prune
  refine WP.seq (VG.Proof.X25519.Arm.WP.cons (s' := t.setReg .r12 (t.sp + BitVec.ofNat 32 S))
    (by simp [reduceExec, S]) (WP.block_nil ?_))
  have hsp := hc.sp
  have ht := hL.top
  obtain e12 : (t.setReg .r12 (t.sp + BitVec.ofNat 32 S)).gpr .r12 = L.E + BitVec.ofNat 32 S := by
    simp [State.setReg, hsp]
  refine WP.mono (PublicKey.pruneOps_ok (q := State.addr L.E + BitVec.ofNat 64 S)
    (by rw [e12]; exact hL.kit.frame_addr (by decide))
    (by rw [e12]; exact hL.kit.frame_fit (by decide))
    (fun j hj => by
      obtain h := hc.writable_frame (Offset.contains_base (State.addr L.E) (d := S + j) (n := 1)
        (k := 248) (by simp only [S]; omega_using [hj]) (by simp only [S]; omega_using [hj]))
      rw [← Offset.add_add] at h
      exact h))
    fun u ⟨um, usp, urd, uwr, ug⟩ => ?_
  obtain hf : Frame [L.fr S 57] t.mem u.mem := by
    rw [um]
    refine (((Frame.refl _ _).writeW (List.mem_singleton_self _) _ ?_).writeW (List.mem_singleton_self _) _
      ?_).writeW (List.mem_singleton_self _) _ ?_
    · have h := Offset.contains_base (State.addr L.E + BitVec.ofNat 64 S) (d := 0) (n := 1) (k := 57) (by omega_using []) (by omega_using [])
      rw [show State.addr L.E + BitVec.ofNat 64 S + BitVec.ofNat 64 0 = State.addr L.E + BitVec.ofNat 64 S from
        BitVec.add_zero _] at h
      exact h
    · exact Offset.contains_base _ (by omega_using []) (by omega_using [])
    · exact Offset.contains_base _ (by omega_using []) (by omega_using [])
  refine ⟨?_, hf, ?_⟩
  · refine hc.of_frame urd uwr usp ?_ hf ?_
    · intro r hr _
      rw [ug r (by rintro rfl; simp [preserved] at hr)]
      exact RegUpd.gpr_setReg_of_ne _ _ (by rintro rfl; simp [preserved] at hr)
    · intro r hr
      rw [List.mem_singleton.mp hr]
      exact .inl (Offset.sub_base _ (by simp only [S]; omega_using []))
  · rw [um, PublicKey.pruned_value]
    unfold Spec.Ed448.prune
    rw [PublicKey.bytesAt_take57]
    rfl

/-! ## The nonce's and the challenge's hashes -/

theorem Lay.Ok.away_hdr (hL : L.Ok) : Away L (L.fr HDR 10) := hL.away_fr (by decide) (by decide)
theorem Lay.Ok.away_k (hL : L.Ok) : Away L (L.fr K 57) := hL.away_fr (by decide) (by decide)
theorem Lay.Ok.away_s (hL : L.Ok) : Away L (L.fr S 57) := hL.away_fr (by decide) (by decide)

/-- `SHAKE256(dom4(0, C) ‖ prefix ‖ M, 114)` in the frame at `HASH`, the
header of `dom4` at `HDR` and the prefix at `K`. -/
theorem nonce_step (hc : Ctx L g m₀ t) (hL : L.Ok) (ha : Arguments L m₀)
    (hh : Spec.Ed448.bytesAt t.mem (State.addr L.E + BitVec.ofNat 64 HDR) 10 = hdrBytes L.ctxLen) :
    WP isa nonceHash t fun u => Ctx L g m₀ u ∧ Frame (W L [L.fr HASH 114]) t.mem u.mem ∧
      Spec.Ed448.bytesAt u.mem (State.addr L.E + BitVec.ofNat 64 HASH) 114 =
        Spec.Ed448.hash (Spec.Ed448.bytesAt m₀ (State.addr L.ctx) L.ctxLen.toNat)
          (Spec.Ed448.bytesAt t.mem (State.addr L.E + BitVec.ofNat 64 K) 57 ++
            Spec.Ed448.bytesAt m₀ (State.addr L.msg) L.len.toNat) := by
  have hk := hL.kit
  obtain wx : Whole.Within ⟨State.addr L.ctx, L.ctxLen.toNat⟩ L.CTX := ⟨0, (BitVec.add_zero _).symm, by simp⟩
  obtain wm : Whole.Within ⟨State.addr L.msg, L.len.toNat⟩ L.MSG := ⟨0, (BitVec.add_zero _).symm, by simp⟩
  obtain rx : L.CTX ∈ L.inputs := by simp [Lay.inputs]
  obtain rm : L.MSG ∈ L.inputs := by simp [Lay.inputs]
  obtain ⟨cx, dx⟩ := hL.input_data rx wx
  obtain ⟨cm, dm⟩ := hL.input_data rm wm
  unfold nonceHash
  -- Zero the state.
  refine WP.seq (WP.mono (hk.zero_ok hc ha (scr_at L)) fun t1 ⟨hc1, hz, hf1⟩ => ?_)
  -- The header.
  refine WP.seq (WP.mono (first_abs hc1 hL ha (src := .frame HDR) (len := .const 10)
    (P := L.E + BitVec.ofNat 32 HDR) (N := 10) (valid_frame (by decide)) (valid_const (by decide)) rfl rfl
    (by rw [hk.frame_addr (by decide)]; exact .inl (frame_within _ (by decide)))
    (by rw [hk.frame_addr (by decide)]; exact hL.away_hdr) (hk.frame_fit (by decide)) (PublicKey.repr_nil hz))
    fun t2 ⟨hc2, hf2, hr2, hp2⟩ => ?_)
  obtain hh1 := hL.away_hdr.bytes (ex := []) (fun _ h => nomatch h) (W.zero hf1) (by change 10 ≤ 2 ^ 64; decide)
  simp only at hh1
  rw [hk.frame_addr (by decide), hh1, hh] at hr2
  obtain hp2' : t2.gpr .r0 = BitVec.ofNat 32 ((hdrBytes L.ctxLen).length % 136) := by rw [hp2, hdr_len]
  -- The context.
  refine WP.seq (WP.mono (next_abs hc2 hL ha (src := .caller 3 0) (len := .caller 4 0) (P := L.ctx)
    (N := L.ctxLen.toNat) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by simp [argVal, Lay.value])
    (by simp [argVal, Lay.value]) cx dx hL.nx hr2 hp2') fun t3 ⟨hc3, hf3, hr3, hp3⟩ => ?_)
  obtain ex := hk.input_bytes hc2 rx wx (by change L.ctxLen.toNat ≤ 2 ^ 64; have := L.ctxLen.isLt; omega_using [])
  simp only at ex
  rw [ex] at hr3 hp3
  -- The prefix.
  refine WP.seq (WP.mono (next_abs hc3 hL ha (src := .frame K) (len := .const 57)
    (P := L.E + BitVec.ofNat 32 K) (N := 57) (valid_frame (by decide)) (valid_const (by decide)) rfl rfl
    (by rw [hk.frame_addr (by decide)]; exact .inl (frame_within _ (by decide)))
    (by rw [hk.frame_addr (by decide)]; exact hL.away_k) (hk.frame_fit (by decide)) hr3 hp3)
    fun t4 ⟨hc4, hf4, hr4, hp4⟩ => ?_)
  obtain hk3 := hL.away_k.bytes (ex := []) (fun _ h => nomatch h)
    (((W.zero hf1).trans (W.abs hf2)).trans (W.abs hf3)) (by change 57 ≤ 2 ^ 64; decide)
  simp only at hk3
  rw [hk.frame_addr (by decide), hk3] at hr4 hp4
  -- The message.
  refine WP.seq (WP.mono (next_abs hc4 hL ha (src := .caller 5 0) (len := LEN) (P := L.msg)
    (N := L.len.toNat) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by simp [argVal, Lay.value])
    (by simp [argVal, Lay.value, LEN]) cm dm hL.nm hr4 hp4) fun t5 ⟨hc5, hf5, hr5, hp5⟩ => ?_)
  obtain em := hk.input_bytes hc4 rm wm (by change L.len.toNat ≤ 2 ^ 64; have := L.len.isLt; omega_using [])
  simp only at em
  rw [em] at hr5 hp5
  -- Pad and squeeze.
  refine WP.seq (WP.mono (hk.pad_step hc5 ha (scr_at L) hr5 hp5) fun t6 ⟨hc6, hf6, hs6⟩ => ?_)
  refine WP.mono (hk.sqz_step hc6 ha (scr_at L) (d := HASH) (by decide) (by decide)) fun u ⟨hu, hf7, hb⟩ =>
    ⟨hu, ((((W.zero hf1).trans (W.abs hf2)).trans ((W.abs hf3).trans (W.abs hf4))).trans
      ((W.abs hf5).trans ((W.abs hf6).trans (W.sqz (by simp) hf7)))), ?_⟩
  rw [hb, hs6, ← PublicKey.shake256_eq, Spec.Ed448.hash,
    dom4_eq L.ctxLen _ _ (by simp [Spec.Ed448.bytesAt])]
  simp only [List.append_assoc]

/-- `SHAKE256(dom4(0, C) ‖ R ‖ A ‖ M, 114)` in the frame at `HASH`, the header
of `dom4` at `HDR` and `R` the first half of `out`. -/
theorem chal_step (hc : Ctx L g m₀ t) (hL : L.Ok) (ha : Arguments L m₀)
    (hh : Spec.Ed448.bytesAt t.mem (State.addr L.E + BitVec.ofNat 64 HDR) 10 = hdrBytes L.ctxLen) :
    WP isa chalHash t fun u => Ctx L g m₀ u ∧ Frame (W L [L.fr HASH 114]) t.mem u.mem ∧
      Spec.Ed448.bytesAt u.mem (State.addr L.E + BitVec.ofNat 64 HASH) 114 =
        Spec.Ed448.hash (Spec.Ed448.bytesAt m₀ (State.addr L.ctx) L.ctxLen.toNat)
          (Spec.Ed448.bytesAt t.mem (State.addr L.out) 57 ++ Spec.Ed448.bytesAt m₀ (State.addr L.pk) 57 ++
            Spec.Ed448.bytesAt m₀ (State.addr L.msg) L.len.toNat) := by
  have hk := hL.kit
  obtain wx : Whole.Within ⟨State.addr L.ctx, L.ctxLen.toNat⟩ L.CTX := ⟨0, (BitVec.add_zero _).symm, by simp⟩
  obtain wp : Whole.Within ⟨State.addr L.pk, 57⟩ L.PK := ⟨0, (BitVec.add_zero _).symm, by simp⟩
  obtain wm : Whole.Within ⟨State.addr L.msg, L.len.toNat⟩ L.MSG := ⟨0, (BitVec.add_zero _).symm, by simp⟩
  obtain rx : L.CTX ∈ L.inputs := by simp [Lay.inputs]
  obtain rp : L.PK ∈ L.inputs := by simp [Lay.inputs]
  obtain rm : L.MSG ∈ L.inputs := by simp [Lay.inputs]
  obtain ⟨cx, dx⟩ := hL.input_data rx wx
  obtain ⟨cp, dp⟩ := hL.input_data rp wp
  obtain ⟨cm, dm⟩ := hL.input_data rm wm
  unfold chalHash
  -- Zero the state.
  refine WP.seq (WP.mono (hk.zero_ok hc ha (scr_at L)) fun t1 ⟨hc1, hz, hf1⟩ => ?_)
  -- The header.
  refine WP.seq (WP.mono (first_abs hc1 hL ha (src := .frame HDR) (len := .const 10)
    (P := L.E + BitVec.ofNat 32 HDR) (N := 10) (valid_frame (by decide)) (valid_const (by decide)) rfl rfl
    (by rw [hk.frame_addr (by decide)]; exact .inl (frame_within _ (by decide)))
    (by rw [hk.frame_addr (by decide)]; exact hL.away_hdr) (hk.frame_fit (by decide)) (PublicKey.repr_nil hz))
    fun t2 ⟨hc2, hf2, hr2, hp2⟩ => ?_)
  obtain hh1 := hL.away_hdr.bytes (ex := []) (fun _ h => nomatch h) (W.zero hf1) (by change 10 ≤ 2 ^ 64; decide)
  simp only at hh1
  rw [hk.frame_addr (by decide), hh1, hh] at hr2
  obtain hp2' : t2.gpr .r0 = BitVec.ofNat 32 ((hdrBytes L.ctxLen).length % 136) := by rw [hp2, hdr_len]
  -- The context.
  refine WP.seq (WP.mono (next_abs hc2 hL ha (src := .caller 3 0) (len := .caller 4 0) (P := L.ctx)
    (N := L.ctxLen.toNat) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by simp [argVal, Lay.value])
    (by simp [argVal, Lay.value]) cx dx hL.nx hr2 hp2') fun t3 ⟨hc3, hf3, hr3, hp3⟩ => ?_)
  obtain ex := hk.input_bytes hc2 rx wx (by change L.ctxLen.toNat ≤ 2 ^ 64; have := L.ctxLen.isLt; omega_using [])
  simp only at ex
  rw [ex] at hr3 hp3
  -- `R`.
  refine WP.seq (WP.mono (next_abs hc3 hL ha (src := .caller 0 0) (len := .const 57) (P := L.out) (N := 57)
    ⟨by decide, by decide⟩ (valid_const (by decide)) (by simp [argVal, Lay.value]) rfl
    (.inr ⟨L.OUT, List.mem_append_right _ (out_in L), r0_within L⟩) hL.away_r0 (by have := hL.no; omega_using [this]) hr3 hp3)
    fun t4 ⟨hc4, hf4, hr4, hp4⟩ => ?_)
  obtain hr3' := hL.away_r0.bytes (ex := []) (fun _ h => nomatch h)
    (((W.zero hf1).trans (W.abs hf2)).trans (W.abs hf3)) (by change 57 ≤ 2 ^ 64; decide)
  simp only at hr3'
  rw [hr3'] at hr4 hp4
  -- `A`.
  refine WP.seq (WP.mono (next_abs hc4 hL ha (src := .caller 2 0) (len := .const 57) (P := L.pk) (N := 57)
    ⟨by decide, by decide⟩ (valid_const (by decide)) (by simp [argVal, Lay.value]) rfl cp dp hL.np hr4 hp4)
    fun t5 ⟨hc5, hf5, hr5, hp5⟩ => ?_)
  obtain ep := hk.input_bytes hc4 rp wp (by change 57 ≤ 2 ^ 64; decide)
  simp only at ep
  rw [ep] at hr5 hp5
  -- The message.
  refine WP.seq (WP.mono (next_abs hc5 hL ha (src := .caller 5 0) (len := LEN) (P := L.msg)
    (N := L.len.toNat) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by simp [argVal, Lay.value])
    (by simp [argVal, Lay.value, LEN]) cm dm hL.nm hr5 hp5) fun t6 ⟨hc6, hf6, hr6, hp6⟩ => ?_)
  obtain em := hk.input_bytes hc5 rm wm (by change L.len.toNat ≤ 2 ^ 64; have := L.len.isLt; omega_using [])
  simp only at em
  rw [em] at hr6 hp6
  -- Pad and squeeze.
  refine WP.seq (WP.mono (hk.pad_step hc6 ha (scr_at L) hr6 hp6) fun t7 ⟨hc7, hf7, hs7⟩ => ?_)
  refine WP.mono (hk.sqz_step hc7 ha (scr_at L) (d := HASH) (by decide) (by decide)) fun u ⟨hu, hf8, hb⟩ =>
    ⟨hu, ((((W.zero hf1).trans (W.abs hf2)).trans ((W.abs hf3).trans (W.abs hf4))).trans
      (((W.abs hf5).trans (W.abs hf6)).trans ((W.abs hf7).trans (W.sqz (by simp) hf8)))), ?_⟩
  rw [hb, hs7, ← PublicKey.shake256_eq, Spec.Ed448.hash,
    dom4_eq L.ctxLen _ _ (by simp [Spec.Ed448.bytesAt])]
  simp only [List.append_assoc]

end VG.Proof.Ed448.Arm.SignCached

end

/-!
# Ed448 signing with a cached public key on ARMv7: the scalar calls

`reduceR_step`: `r`, the nonce's hash reduced modulo `L`, into the second
half of `out`; `base_step`: `R = [r]B` into its first half, given the
reference comb's agreement with the specification (`BaseCombOk`, a
hypothesis); `reduceK_step`: `k` at `K`; `mulAdd_step`:
`S = (r + k s) mod L` over `r` (`vg_ed448_scalar_mul_add`'s output may be
one of its inputs); `wipe_step`: the locals cleared. Each through
`Whole.call_ok` with the callee's contract on this target, and stating what
it may write.
-/

@[expose] public section

namespace VG.Proof.Ed448.Arm.SignCached

open VG VG.Arm VG.Impl.Ed448.Arm.SignCached VG.Impl.Ed25519.Arm.Whole
open VG.Proof.Ed25519.Arm (Whole.Ctx Whole.FR Whole.Within Whole.call_ok Whole.Ctx.zeroWords)
open VG.Proof.Ed448.Arm.Shake (Slot valid Kit Args argVal kWr kArgs valid_const valid_frame frame_within
  frame_bytes bytes_setup)
open VG.Proof.Ed448.Arm (scalarReduceLocal scalarReduce_ok scalarBaseLocal scalarBase_ok scalarMulAddLocal
  scalarMulAdd_ok)
open VG.Proof.Ed448.Arm (baseSlotLocal baseSlotR baseSlot_ok scalarBaseS_ok scalarBaseS_noFrames)
open VG.Proof.Arm (Contract.slot_pre Contract.slot_post slotReg slotAddr)
open VG.Proof.Ed448 (BaseCombOk)

variable {fv : Bool}

variable {L : Lay} {g : Reg → BitVec 32} {m₀ : Mem} {t : State}

theorem W.call {ex : List Region} {k : Nat} (hk : k ≤ 8) {m1 m2 m3 : Mem}
    (h1 : Frame [⟨State.addr L.E, k⟩] m1 m2) (h2 : Frame ex m2 m3) : Frame (W L ex) m1 m3 := by
  refine (Frame.sub h1 fun r hr => ⟨kArgs L.E 8, List.mem_cons_self, ?_⟩).trans
    (h2.mono fun r hr => List.mem_cons_of_mem _ (List.mem_append_left _ hr))
  rw [List.mem_singleton.mp hr]
  exact Region.sub_prefix hk

theorem gpr_entry {s : State} {rd wr : List Region} {r : Reg} (hr : r ∉ linkRegs) :
    (s.callEntry.withRegions rd wr).gpr r = s.gpr r := by
  rw [State.withRegions_gpr, State.callEntry_gpr _ hr]

/-! ## `r` -/

theorem reduce_noFrames : Impl.Ed448.Arm.scalarReduce.noFrames = true := by lit_decide

def ReduceArgs (L : Lay) (out wide : BitVec 32) (t : State) : Prop :=
  t.gpr .r0 = out ∧ t.gpr .r1 = wide ∧ t.gpr .r2 = L.scr

/-- `vg_ed448_scalar_reduce` from 114 bytes of the frame at `HASH` into `O`. -/
theorem reduce_pre (hL : L.Ok) {o : BitVec 32} {O : Region} (hO : O = ⟨State.addr o, 57⟩)
    (hof : o.toNat + 57 ≤ 2 ^ 32) (hoh : O.Disjoint (L.fr HASH 114)) (hos : O.Disjoint L.SCR)
    (ha : ReduceArgs L o (L.E + BitVec.ofNat 32 HASH) t) :
    scalarReduceLocal.pre (t.callEntry.withRegions [L.fr HASH 114] [O, L.SCR]) := by
  obtain ⟨h0, h1, h2⟩ := ha
  subst hO
  simp only [scalarReduceLocal]
  rw [gpr_entry (by decide : Reg.r0 ∉ linkRegs), gpr_entry (by decide : Reg.r1 ∉ linkRegs),
    gpr_entry (by decide : Reg.r2 ∉ linkRegs), h0, h1, h2, State.withRegions_rd, State.withRegions_wr,
    hL.kit.frame_addr (by decide)]
  exact ⟨rfl, rfl, hoh, hos, hL.kit.stack_scr (by decide), hof, hL.kit.frame_fit (by decide), hL.nc⟩

theorem reduce_covers {O : Region} (hO : Whole.Within O (Whole.FR L.E) ∨ ∃ R ∈ L.outputs, Whole.Within O R) :
    Covers ([L.fr HASH 114] ++ [O, L.SCR]) (L.inputs ++ Whole.FR L.E :: L.outputs) := by
  refine Shake.covers_of fun r hr => ?_
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact .inl (frame_within _ (by decide))
  · rcases hO with h | ⟨R, hR, h⟩
    · exact .inl h
    · exact .inr ⟨R, List.mem_append_right _ hR, h⟩
  · exact .inr ⟨L.SCR, List.mem_append_right _ (scr_in L), scr_within L⟩

theorem reduce_writes {O : Region} (hO : Whole.Within O (Whole.FR L.E) ∨ ∃ R ∈ L.outputs, Whole.Within O R) :
    ∀ r ∈ [O, L.SCR], Whole.Within r (Whole.FR L.E) ∨ ∃ R ∈ L.outputs, Whole.Within r R := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact hO
  · exact .inr ⟨L.SCR, scr_in L, scr_within L⟩

/-- The call, from its arguments in registers. -/
theorem reduce_call (hc : Ctx L g m₀ t) (hL : L.Ok) {o : BitVec 32} {O : Region} (hO : O = ⟨State.addr o, 57⟩)
    (hof : o.toNat + 57 ≤ 2 ^ 32) (hoh : O.Disjoint (L.fr HASH 114)) (hos : O.Disjoint L.SCR)
    (hw : Whole.Within O (Whole.FR L.E) ∨ ∃ R ∈ L.outputs, Whole.Within O R)
    (ha : ReduceArgs L o (L.E + BitVec.ofNat 32 HASH) t) :
    WP isa (.call "vg_ed448_scalar_reduce" Impl.Ed448.Arm.scalarReduce) t fun u => Ctx L g m₀ u ∧
      Frame [O, L.SCR] t.mem u.mem ∧
      Spec.Ed448.bytesAt u.mem (State.addr o) 57 =
        Spec.Ed448.scalarReduce (Spec.Ed448.bytesAt t.mem (State.addr L.E + BitVec.ofNat 64 HASH) 114) := by
  refine Whole.call_ok hc scalarReduce_ok reduce_noFrames (reduce_pre hL hO hof hoh hos ha) (reduce_covers hw)
    (reduce_writes hw) fun v hv hf hp => ⟨hv, hf, ?_⟩
  change Spec.Ed448.bytesAt v.mem (State.addr (t.callEntry.gpr .r0)) 57 =
    Spec.Ed448.scalarReduce (Spec.Ed448.bytesAt t.mem (State.addr (t.callEntry.gpr .r1)) 114) at hp
  rw [State.callEntry_gpr _ (by decide : Reg.r0 ∉ linkRegs),
    State.callEntry_gpr _ (by decide : Reg.r1 ∉ linkRegs), ha.1, ha.2.1, hL.kit.frame_addr (by decide)] at hp
  exact hp

/-- `r` into the second half of `out`. -/
theorem reduceR_step (hc : Ctx L g m₀ t) (hL : L.Ok) (ha : Arguments L m₀) :
    WP isa (callWith reduceRArgs "vg_ed448_scalar_reduce" Impl.Ed448.Arm.scalarReduce) t fun u =>
      Ctx L g m₀ u ∧ Frame (W L [L.ob 57 57, L.SCR]) t.mem u.mem ∧
      Spec.Ed448.bytesAt u.mem (State.addr L.out + BitVec.ofNat 64 57) 57 =
        Spec.Ed448.scalarReduce (Spec.Ed448.bytesAt t.mem (State.addr L.E + BitVec.ofNat 64 HASH) 114) := by
  refine WP.seq (WP.mono (hL.kit.setup_ok hc ha
    (args := [(.r0, .caller 0 57), (.r1, .frame HASH), (.r2, .caller SC 0)]) (stk := [])
    (by decide) (by simp only [List.forall_mem_cons]
                    exact ⟨⟨by decide, by decide⟩, valid_frame (by decide), ⟨by decide, by decide⟩, fun _ h => nomatch h⟩)
    (by simp [preserved]) (by decide) (by simp))
    fun u ⟨hu, hm, hs, _⟩ => ?_)
  have h0 := hs (.r0, .caller 0 57) (by simp)
  have h1 := hs (.r1, .frame HASH) (by simp)
  have h2 := hs (.r2, .caller SC 0) (by simp)
  simp only [argVal, Lay.value, SC, BitVec.add_zero] at h0 h1 h2
  have he := bytes_setup hm (D := L.fr HASH 114) (Shake.frame_out (by decide) (by decide)) (by change 114 ≤ 2 ^ 64; decide)
  simp only at he
  refine WP.mono (reduce_call hu hL (o := L.out + BitVec.ofNat 32 57) (O := L.ob 57 57)
    (by rw [hL.ob_addr (by decide)]) (hL.ob_fit (by decide) (by decide)) (hL.ob_stk (by decide) (by decide))
    (hL.ob_scr (by decide)) (.inr ⟨L.OUT, out_in L, Lay.Ok.ob_within (by decide)⟩) ⟨h0, h1, h2⟩)
    fun v ⟨hv, hf, hp⟩ => ⟨hv, W.call (by simp) hm hf, ?_⟩
  rw [← hL.ob_addr (by decide), hp, he]

/-! ## `R` -/

def BaseArgs (L : Lay) (t : State) : Prop :=
  t.gpr .r0 = L.out ∧ t.gpr .r1 = L.out + BitVec.ofNat 32 57 ∧ t.gpr .r2 = L.scr

theorem base_pre (hL : L.Ok) (ha : BaseArgs L t) (hsy : t.syms VG.Impl.Ed448.Arm.combSym = L.T) (hw : Tbl L t.mem) :
    scalarBaseLocal.pre (t.callEntry.withRegions [L.ob 57 57, L.TB] [L.R0, L.SCR]) := by
  obtain ⟨h0, h1, h2⟩ := ha
  have sy : (t.callEntry.withRegions [L.ob 57 57, L.TB] [L.R0, L.SCR]).syms VG.Impl.Ed448.Arm.combSym = L.T := hsy
  simp only [scalarBaseLocal]
  rw [gpr_entry (by decide : Reg.r0 ∉ linkRegs), gpr_entry (by decide : Reg.r1 ∉ linkRegs),
    gpr_entry (by decide : Reg.r2 ∉ linkRegs), h0, h1, h2, sy, State.withRegions_rd, State.withRegions_wr,
    State.withRegions_mem, State.callEntry_mem, hL.ob_addr (by decide)]
  exact ⟨rfl, rfl, hL.oc.sub_left (r0_sub L), hL.ob_scr (by decide), by have := hL.no; omega_using [this],
    hL.ob_fit (by decide) (by decide), hL.nc, hL.tfit, hw, hL.tscr⟩

/-- The table in a memory the body leaves it in. -/
theorem Ctx.tbl (hc : Ctx L g m₀ t) (hL : L.Ok) (hw : Tbl L m₀) : Tbl L t.mem := fun j hj => by
  rw [← hw j hj]
  exact hc.frame.readW (r := L.TB) (Offset.contains_base _ (by omega_using [hj]) (by omega_using [hj]))
    (hL.inputs_out (tb_input L)) (by decide)

theorem base_writes (L : Lay) : ∀ r ∈ [L.R0, L.SCR],
    Whole.Within r (Whole.FR L.E) ∨ ∃ R ∈ L.outputs, Whole.Within r R := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact .inr ⟨L.OUT, out_in L, r0_within L⟩
  · exact .inr ⟨L.SCR, scr_in L, scr_within L⟩

theorem slot_addrSC (hL : L.Ok) :
    State.addr (L.E + BitVec.ofNat 32 Impl.Ed448.Arm.BASESLOT) =
      State.addr L.E + BitVec.ofNat 64 Impl.Ed448.Arm.BASESLOT :=
  addr_add (by have := hL.top; simp only [Impl.Ed448.Arm.BASESLOT]; omega_using [this])

/-- The precondition of the call, its slot holding the multiplication's address. -/
theorem baseS_pre (hL : L.Ok) (hc : Ctx L g m₀ t) (ha : BaseArgs L t)
    (hm : t.mem.readW (State.addr L.E + BitVec.ofNat 64 Impl.Ed448.Arm.BASESLOT) 32 =
      t.syms (Impl.X448.Arm.mulName fv)) (hsy : t.syms VG.Impl.Ed448.Arm.combSym = L.T) (hw : Tbl L t.mem) :
    (baseSlotLocal fv).pre (t.callEntry.withRegions ([L.ob 57 57, L.TB] ++ [baseSlotR L.E]) [L.R0, L.SCR]) := by
  have hs : slotReg Impl.Ed448.Arm.BASESLOT t.callEntry = baseSlotR L.E := by
    simp only [slotReg, slotAddr, baseSlotR, State.callEntry_sp, hc.sp, slot_addrSC hL]
  rw [← hs]
  refine Contract.slot_pre (base_pre hL ha hsy hw) ?_ ?_
  · rw [show slotAddr Impl.Ed448.Arm.BASESLOT t.callEntry = (baseSlotR L.E).base from congrArg Region.base hs,
      State.callEntry_mem]
    exact hm
  · intro w hw
    rw [hs]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact (hL.ko.sub_left (Offset.sub_base _ (by decide : Impl.Ed448.Arm.BASESLOT + 4 ≤ 280))).sub_right
        (r0_sub L)
    · exact hL.kc.sub_left (Offset.sub_base _ (by decide : Impl.Ed448.Arm.BASESLOT + 4 ≤ 280))

theorem baseS_covers (L : Lay) :
    Covers (([L.ob 57 57, L.TB] ++ [baseSlotR L.E]) ++ [L.R0, L.SCR]) (L.inputs ++ Whole.FR L.E :: L.outputs) := by
  refine Shake.covers_of fun r hr => ?_
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact .inr ⟨L.OUT, List.mem_append_right _ (out_in L), Lay.Ok.ob_within (by decide)⟩
  · exact .inr ⟨L.TB, List.mem_append_left _ (tb_input L), 0, by simp⟩
  · exact .inl ⟨Impl.Ed448.Arm.BASESLOT, rfl, by change Impl.Ed448.Arm.BASESLOT + 4 ≤ 248; decide⟩
  · exact .inr ⟨L.OUT, List.mem_append_right _ (out_in L), r0_within L⟩
  · exact .inr ⟨L.SCR, List.mem_append_right _ (scr_in L), scr_within L⟩

theorem base_step (hl : BaseCombOk) (hc : Ctx L g m₀ t) (hL : L.Ok) (ha : Arguments L m₀) (hw : Tbl L m₀)
    (hsy : t.syms VG.Impl.Ed448.Arm.combSym = L.T) :
    WP isa (baseCall fv) t fun u =>
      Ctx L g m₀ u ∧ Frame (W L [baseSlotR L.E, L.R0, L.SCR]) t.mem u.mem ∧
      Spec.Ed448.bytesAt u.mem (State.addr L.out) 57 =
        Spec.Ed448.scalarBase (Spec.Ed448.bytesAt t.mem (State.addr L.out + BitVec.ofNat 64 57) 57) := by
  refine WP.seq (WP.mono_syms (hL.kit.setup_ok hc ha
    (args := [(.r0, .caller 0 0), (.r1, .caller 0 57), (.r2, .caller SC 0)]) (stk := [])
    (by decide) (by simp only [List.forall_mem_cons]
                    exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, fun _ h => nomatch h⟩)
    (by simp [preserved]) (by decide) (by simp))
    fun u ⟨hu, hm, hs, _⟩ syu => ?_)
  have h0 := hs (.r0, .caller 0 0) (by simp)
  have h1 := hs (.r1, .caller 0 57) (by simp)
  have h2 := hs (.r2, .caller SC 0) (by simp)
  simp only [argVal, Lay.value, SC, BitVec.add_zero] at h0 h1 h2
  have he := frame_bytes hm (D := L.ob 57 57) (fun r hr => by
    rw [List.mem_singleton.mp hr]; exact (hL.ko.sub_left (Region.sub_prefix (by decide))).symm.sub_left
      (Lay.Ok.ob_sub (by decide))) (by change 57 ≤ 2 ^ 64; decide)
  simp only at he
  refine WP.seq (WP.mono_syms (baseSlot_ok (fv := fv) hu (by have := hL.top; omega_using [this]))
    fun w ⟨hw', hf, hsl, hg⟩ syw => ?_)
  have e0 : w.gpr .r0 = L.out := (hg .r0 (by decide) (by decide)).trans h0
  have e1 : w.gpr .r1 = L.out + BitVec.ofNat 32 57 := (hg .r1 (by decide) (by decide)).trans h1
  have e2 : w.gpr .r2 = L.scr := (hg .r2 (by decide) (by decide)).trans h2
  have he' := frame_bytes hf (D := L.ob 57 57) (fun r hr => by
    rw [List.mem_singleton.mp hr]
    exact hL.ob_stk (d := Impl.Ed448.Arm.BASESLOT) (k := 4) (by decide) (by decide)) (by change 57 ≤ 2 ^ 64; decide)
  simp only at he'
  refine Whole.call_ok hw' (scalarBaseS_ok hl) scalarBaseS_noFrames (baseS_pre hL hw' ⟨e0, e1, e2⟩ hsl
      (by rw [syw, syu]; exact hsy) (Ctx.tbl hw' hL hw))
    (baseS_covers L) (base_writes L) fun v hv hf' hp => ⟨hv, W.call (by simp) hm ?_, ?_⟩
  · exact (hf.mono fun r hr => List.mem_cons.mpr (.inl (List.mem_singleton.mp hr))).trans
      (hf'.mono fun r hr => List.mem_cons_of_mem _ hr)
  have hp := Contract.slot_post hp
  change Spec.Ed448.bytesAt v.mem (State.addr (w.callEntry.gpr .r0)) 57 =
    Spec.Ed448.scalarBase (Spec.Ed448.bytesAt w.mem (State.addr (w.callEntry.gpr .r1)) 57) at hp
  rw [State.callEntry_gpr _ (by decide : Reg.r0 ∉ linkRegs),
    State.callEntry_gpr _ (by decide : Reg.r1 ∉ linkRegs), e0, e1, hL.ob_addr (by decide), he', he] at hp
  exact hp

/-! ## `k` -/

theorem reduceK_step (hc : Ctx L g m₀ t) (hL : L.Ok) (ha : Arguments L m₀) :
    WP isa (callWith reduceKArgs "vg_ed448_scalar_reduce" Impl.Ed448.Arm.scalarReduce) t fun u =>
      Ctx L g m₀ u ∧ Frame (W L [L.fr K 57, L.SCR]) t.mem u.mem ∧
      Spec.Ed448.bytesAt u.mem (State.addr L.E + BitVec.ofNat 64 K) 57 =
        Spec.Ed448.scalarReduce (Spec.Ed448.bytesAt t.mem (State.addr L.E + BitVec.ofNat 64 HASH) 114) := by
  refine WP.seq (WP.mono (hL.kit.setup_ok hc ha
    (args := [(.r0, .frame K), (.r1, .frame HASH), (.r2, .caller SC 0)]) (stk := [])
    (by decide) (by simp only [List.forall_mem_cons]
                    exact ⟨valid_frame (by decide), valid_frame (by decide), ⟨by decide, by decide⟩, fun _ h => nomatch h⟩)
    (by simp [preserved]) (by decide) (by simp))
    fun u ⟨hu, hm, hs, _⟩ => ?_)
  have h0 := hs (.r0, .frame K) (by simp)
  have h1 := hs (.r1, .frame HASH) (by simp)
  have h2 := hs (.r2, .caller SC 0) (by simp)
  simp only [argVal, Lay.value, SC, BitVec.add_zero] at h0 h1 h2
  have he := bytes_setup hm (D := L.fr HASH 114) (Shake.frame_out (by decide) (by decide)) (by change 114 ≤ 2 ^ 64; decide)
  simp only at he
  refine WP.mono (reduce_call hu hL (o := L.E + BitVec.ofNat 32 K) (O := L.fr K 57)
    (by rw [hL.kit.frame_addr (by decide)]) (hL.kit.frame_fit (by decide)) (fr_fr (by decide) (by decide) (by decide))
    (hL.kit.stack_scr (by decide)) (.inl (frame_within _ (by decide))) ⟨h0, h1, h2⟩)
    fun v ⟨hv, hf, hp⟩ => ⟨hv, W.call (by simp) hm hf, ?_⟩
  rw [← hL.kit.frame_addr (by decide), hp, he]

/-! ## `S` -/

theorem mulAdd_noFrames : Impl.Ed448.Arm.scalarMulAdd.noFrames = true := by lit_decide

def MulArgs (L : Lay) (t : State) : Prop :=
  t.gpr .r0 = L.out + BitVec.ofNat 32 57 ∧ t.gpr .r1 = L.out + BitVec.ofNat 32 57 ∧
    t.gpr .r2 = L.E + BitVec.ofNat 32 K ∧ t.gpr .r3 = L.E + BitVec.ofNat 32 S ∧ stackArg t 0 = L.scr

def mulRd (L : Lay) : List Region := [L.ob 57 57, L.fr K 57, L.fr S 57, kArgs L.E 4]

theorem mul_pre (hL : L.Ok) (he : t.sp = L.E) (ha : MulArgs L t) :
    scalarMulAddLocal.pre (t.callEntry.withRegions (mulRd L) [L.ob 57 57, L.SCR]) := by
  obtain ⟨h0, h1, h2, h3, a0⟩ := ha
  have sa : stackArg (t.callEntry.withRegions (mulRd L) [L.ob 57 57, L.SCR]) 0 = stackArg t 0 := rfl
  have spa : State.addr (t.callEntry.withRegions (mulRd L) [L.ob 57 57, L.SCR]).sp = State.addr L.E := by
    simp [State.withRegions_sp, State.callEntry_sp, he]
  simp only [scalarMulAddLocal]
  rw [gpr_entry (by decide : Reg.r0 ∉ linkRegs), gpr_entry (by decide : Reg.r1 ∉ linkRegs),
    gpr_entry (by decide : Reg.r2 ∉ linkRegs), gpr_entry (by decide : Reg.r3 ∉ linkRegs), h0, h1, h2, h3,
    sa, a0, spa, State.withRegions_rd, State.withRegions_wr, hL.ob_addr (by decide),
    hL.kit.frame_addr (by decide), hL.kit.frame_addr (by decide)]
  have ht := hL.kit.top
  have hsp : (t.callEntry.withRegions (mulRd L) [L.ob 57 57, L.SCR]).sp = L.E := by
    simp [State.withRegions_sp, State.callEntry_sp, he]
  refine ⟨rfl, rfl, hL.ob_scr (by decide), hL.ob_scr (by decide), hL.kit.stack_scr (by decide),
    hL.kit.stack_scr (by decide),
    (hL.ko.sub_left (Region.sub_prefix (by decide : 4 ≤ 280))).symm.sub_left (Lay.Ok.ob_sub (by decide)),
    (hL.kc.sub_left (Region.sub_prefix (by decide : 4 ≤ 280))).symm,
    hL.ob_fit (by decide) (by decide), hL.ob_fit (by decide) (by decide), hL.kit.frame_fit (by decide),
    hL.kit.frame_fit (by decide), hL.nc, by rw [hsp]; omega_using [ht]⟩

theorem mul_covers (L : Lay) : Covers (mulRd L ++ [L.ob 57 57, L.SCR]) (L.inputs ++ Whole.FR L.E :: L.outputs) := by
  refine Shake.covers_of fun r hr => ?_
  simp only [mulRd, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inr ⟨L.OUT, List.mem_append_right _ (out_in L), Lay.Ok.ob_within (by decide)⟩
  · exact .inl (frame_within _ (by decide))
  · exact .inl (frame_within _ (by decide))
  · exact .inl (Shake.args_within _ (by decide))
  · exact .inr ⟨L.OUT, List.mem_append_right _ (out_in L), Lay.Ok.ob_within (by decide)⟩
  · exact .inr ⟨L.SCR, List.mem_append_right _ (scr_in L), scr_within L⟩

theorem mul_writes (L : Lay) : ∀ r ∈ [L.ob 57 57, L.SCR],
    Whole.Within r (Whole.FR L.E) ∨ ∃ R ∈ L.outputs, Whole.Within r R := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact .inr ⟨L.OUT, out_in L, Lay.Ok.ob_within (by decide)⟩
  · exact .inr ⟨L.SCR, scr_in L, scr_within L⟩

theorem mulAdd_step (hc : Ctx L g m₀ t) (hL : L.Ok) (ha : Arguments L m₀) :
    WP isa (callWith mulAddArgs "vg_ed448_scalar_mul_add" Impl.Ed448.Arm.scalarMulAdd) t fun u =>
      Ctx L g m₀ u ∧ Frame (W L [L.ob 57 57, L.SCR]) t.mem u.mem ∧
      Spec.Ed448.bytesAt u.mem (State.addr L.out + BitVec.ofNat 64 57) 57 =
        Spec.Ed448.scalarMulAdd (Spec.Ed448.bytesAt t.mem (State.addr L.out + BitVec.ofNat 64 57) 57)
          (Spec.Ed448.bytesAt t.mem (State.addr L.E + BitVec.ofNat 64 K) 57)
          (Spec.Ed448.bytesAt t.mem (State.addr L.E + BitVec.ofNat 64 S) 57) := by
  refine WP.seq (WP.mono (hL.kit.setup_ok hc ha
    (args := [(.r0, .caller 0 57), (.r1, .caller 0 57), (.r2, .frame K), (.r3, .frame S)]) (stk := [.caller SC 0])
    (by decide) (by simp only [List.forall_mem_cons]; exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
      valid_frame (by decide), valid_frame (by decide), fun _ h => nomatch h⟩)
    (by simp [preserved]) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨⟨by decide, by decide⟩, fun _ h => nomatch h⟩))
    fun u ⟨hu, hm, hs, st, _⟩ => ?_)
  have h0 := hs (.r0, .caller 0 57) (by simp)
  have h1 := hs (.r1, .caller 0 57) (by simp)
  have h2 := hs (.r2, .frame K) (by simp)
  have h3 := hs (.r3, .frame S) (by simp)
  have a0 := st 0 (by simp)
  simp only [argVal, Lay.value, SC, BitVec.add_zero, List.getElem_cons_zero] at h0 h1 h2 h3 a0
  have eo := frame_bytes hm (D := L.ob 57 57) (fun r hr => by
    rw [List.mem_singleton.mp hr]; exact (hL.ko.sub_left (Region.sub_prefix (by decide))).symm.sub_left
      (Lay.Ok.ob_sub (by decide))) (by change 57 ≤ 2 ^ 64; decide)
  have ek := bytes_setup hm (D := L.fr K 57) (Shake.frame_out (by decide) (by decide)) (by change 57 ≤ 2 ^ 64; decide)
  have es := bytes_setup hm (D := L.fr S 57) (Shake.frame_out (by decide) (by decide)) (by change 57 ≤ 2 ^ 64; decide)
  simp only at eo ek es
  refine Whole.call_ok hu scalarMulAdd_ok mulAdd_noFrames (mul_pre hL hu.sp ⟨h0, h1, h2, h3, a0⟩) (mul_covers L)
    (mul_writes L) fun v hv hf hp => ⟨hv, W.call (by decide) hm hf, ?_⟩
  change Spec.Ed448.bytesAt v.mem (State.addr (u.callEntry.gpr .r0)) 57 =
    Spec.Ed448.scalarMulAdd (Spec.Ed448.bytesAt u.mem (State.addr (u.callEntry.gpr .r1)) 57)
      (Spec.Ed448.bytesAt u.mem (State.addr (u.callEntry.gpr .r2)) 57)
      (Spec.Ed448.bytesAt u.mem (State.addr (u.callEntry.gpr .r3)) 57) at hp
  rw [State.callEntry_gpr _ (by decide : Reg.r0 ∉ linkRegs), State.callEntry_gpr _ (by decide : Reg.r1 ∉ linkRegs),
    State.callEntry_gpr _ (by decide : Reg.r2 ∉ linkRegs), State.callEntry_gpr _ (by decide : Reg.r3 ∉ linkRegs),
    h0, h1, h2, h3, hL.ob_addr (by decide), hL.kit.frame_addr (by decide), hL.kit.frame_addr (by decide),
    eo, ek, es] at hp
  exact hp

/-! ## The locals, cleared -/

theorem wipe_step (hc : Ctx L g m₀ t) (hL : L.Ok) :
    WP isa (.block wipe) t fun u => Ctx L g m₀ u ∧
      Spec.Ed448.bytesAt u.mem (State.addr L.out) 114 = Spec.Ed448.bytesAt t.mem (State.addr L.out) 114 := by
  refine WP.mono (Whole.Ctx.zeroWords hc (by have := hL.top; omega_using [this]) (start := 2) (count := 60) (by decide))
    fun u ⟨hu, hf, _⟩ => ⟨hu, ?_⟩
  refine frame_bytes hf (D := L.OUT) (fun r hr => ?_) (by change 114 ≤ 2 ^ 64; decide)
  rw [List.mem_singleton.mp hr]
  exact (hL.ko.sub_left (Offset.sub_base _ (by decide : 4 * 2 + 4 * 60 ≤ 280))).symm

end VG.Proof.Ed448.Arm.SignCached

end

/-! ### `Ed448.Arm.SignCached.CT`, which only this module used -/

section

/-!
# Ed448 signing with a cached public key on ARMv7: constant time

As `vg_ed448_verify`'s on this target: two runs from the same pointers,
lengths and `sp` set up the same arguments for every call, each callee is
constant time under its own contract, and the blocks between the calls
address memory only through `sp`, `r12` and `scratch`
(`Proof/Ed448/Arm/Shake/CT.lean`); the positions the absorptions return
depend only on the lengths.
-/

@[expose] public section

namespace VG.Proof.Ed448.Arm.SignCached

open VG VG.Arm VG.Impl.Ed448.Arm.SignCached VG.Impl.Ed448.Arm.Shake VG.Impl.Ed25519.Arm.Whole
open VG.Proof.Ed25519.Arm (Whole.FR Whole.rel_wp Whole.keepSym Whole.CallReady Whole.block_cons_ct Whole.block_nil_ct Whole.Within
  Whole.call_ok Whole.zeroWords_ct)
open VG.Proof.Ed448.Arm.Shake (Kit Args argVal kWr kArgs Two Slots valid_const valid_frame frame_within DataOk
  hdr_len)
open VG.Proof.Ed448.Arm (scalarReduceLocal scalarReduce_ok scalarReduce_ct scalarBaseLocal
  scalarMulAddLocal scalarMulAdd_ok scalarMulAdd_ct baseSlotLocal baseSlotR baseSlot_ok scalarBaseS_ok scalarBaseS_ct
  scalarBaseS_noFrames)
open VG.Proof.Arm (Contract.slot_pub)
open VG.Proof.Ed448 (BaseCombOk)

variable {fv : Bool}

variable {L : Lay} {g₁ g₂ : Reg → BitVec 32} {m₁ m₂ : Mem}

abbrev T2 (L : Lay) (g₁ g₂ : Reg → BitVec 32) (m₁ m₂ : Mem) (P : State → Prop) :=
  Two L.E L.inputs L.outputs g₁ g₂ m₁ m₂ P

/-! ## The hashes -/

theorem seed_ct (hL : L.Ok) (ha : Arguments L m₁) (hb : Arguments L m₂) :
    RelCT isa (T2 L g₁ g₂ m₁ m₂ fun _ => True) seedHash (T2 L g₁ g₂ m₁ m₂ fun _ => True) := by
  have hk := hL.kit
  obtain ⟨cs, ds⟩ := hL.input_data (R := L.SEED) (D := ⟨State.addr L.seed, 57⟩) (by simp [Lay.inputs])
    ⟨0, (BitVec.add_zero _).symm, by simp⟩
  obtain e1 : argVal L.E L.value (.caller 1 0) = L.seed := by simp [argVal, Lay.value]
  have e57 : (argVal L.E L.value (.const 57)).toNat = 57 := rfl
  obtain a := hk.first_ct (g₁ := g₁) (g₂ := g₂) ha hb (scr_at L) (src := .caller 1 0) (len := .const 57)
    ⟨by decide, by decide⟩ (valid_const (by decide)) (by rw [e1, e57]; exact cs) (by rw [e1, e57]; exact ds.kwr)
    (by rw [e1, e57]; exact hL.ne)
  exact (hk.zeroState_ct ha hb (scr_at L)).seq (a.seq ((hk.padStep_ct ha hb (scr_at L) _
    (Nat.mod_lt _ (by decide))).seq (hk.sqzStep_ct ha hb (scr_at L) (by decide) (by decide))))

theorem prune_sp_ct : RelCT isa (fun a b => a.sp = b.sp) prune (fun a b => a.sp = b.sp) := by
  unfold prune
  refine RelCT.seq (M := isa) (R := fun a b => a.sp = b.sp ∧ a.gpr .r12 = b.gpr .r12) ?_
    ((Shake.r12_ct Impl.Ed448.Arm.PublicKey.pruneOps (by decide) ?_).mono (fun _ _ h => h) (fun _ _ h => h.1))
  · refine Whole.block_cons_ct (fun a b a' b' hp ea eb => ?_) Whole.block_nil_ct
    simp only [exec, S, show 122 < 256 from by decide, ite_true, Option.some.injEq] at ea eb
    subst a' b'
    exact ⟨rfl, hp, congrArg (· + BitVec.ofNat 32 122) hp⟩
  · intro i hi a b h
    simp only [Impl.Ed448.Arm.PublicKey.pruneOps, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [addrs, h]

theorem prune_ct (hL : L.Ok) : RelCT isa (T2 L g₁ g₂ m₁ m₂ fun _ => True) prune (T2 L g₁ g₂ m₁ m₂ fun _ => True) := by
  refine Whole.rel_wp (prune_sp_ct.mono (fun _ _ h => h.1.1.sp.trans h.2.1.sp.symm)
    (fun _ _ _ => trivial)) ?_ ?_
  · intro t ⟨hc, _⟩
    exact WP.mono (prune_step hc hL) fun _ ⟨hu, _⟩ => ⟨hu, trivial⟩
  · intro t ⟨hc, _⟩
    exact WP.mono (prune_step hc hL) fun _ ⟨hu, _⟩ => ⟨hu, trivial⟩

/-- An absorption of input data. -/
theorem input_ct (hL : L.Ok) (ha : Arguments L m₁) (hb : Arguments L m₂) (P : Nat) (hP : P < 136)
    {src len : Value} (vs : Shake.valid 12 src) (vl : Shake.valid 12 len) {R : Region} (hR : R ∈ L.inputs)
    (hw : Whole.Within ⟨State.addr (argVal L.E L.value src), (argVal L.E L.value len).toNat⟩ R)
    (hfit : (argVal L.E L.value src).toNat + (argVal L.E L.value len).toNat ≤ 2 ^ 32) :
    RelCT isa (T2 L g₁ g₂ m₁ m₂ fun s => s.gpr .r0 = BitVec.ofNat 32 P) (absorb (nextArgs SC src len))
      (T2 L g₁ g₂ m₁ m₂ fun s => s.gpr .r0 = BitVec.ofNat 32 ((P + (argVal L.E L.value len).toNat) % 136)) :=
  let h := hL.input_data hR hw
  hL.kit.next_ct ha hb (scr_at L) P hP vs vl h.1 h.2.kwr hfit

/-- An absorption of the frame's bytes at `d`. -/
theorem local_ct (hL : L.Ok) (ha : Arguments L m₁) (hb : Arguments L m₂) (P : Nat) (hP : P < 136)
    {d k : Nat} (h8 : 8 ≤ d) (hd : d + k ≤ 248) (hk : k < 65536) :
    RelCT isa (T2 L g₁ g₂ m₁ m₂ fun s => s.gpr .r0 = BitVec.ofNat 32 P) (absorb (nextArgs SC (.frame d) (.const k)))
      (T2 L g₁ g₂ m₁ m₂ fun s => s.gpr .r0 = BitVec.ofNat 32 ((P + (argVal L.E L.value (.const k)).toNat) % 136)) := by
  obtain hkn : (argVal L.E L.value (.const k)).toNat = k := by
    simp only [argVal, BitVec.toNat_ofNat]; omega_using [hd]
  have hd' : argVal L.E L.value (.frame d) = L.E + BitVec.ofNat 32 d := rfl
  exact hL.kit.next_ct ha hb (scr_at L) P hP (valid_frame (by omega_using [hd])) (valid_const hk)
    (by rw [hd', hkn, hL.kit.frame_addr (by omega_using [hd])]; exact .inl (frame_within _ hd))
    (by rw [hd', hkn, hL.kit.frame_addr (by omega_using [hd])]; exact (hL.away_fr h8 hd).kwr)
    (by rw [hd', hkn]; exact hL.kit.frame_fit hd)

theorem hdrAbs_ct (hL : L.Ok) (ha : Arguments L m₁) (hb : Arguments L m₂) :
    RelCT isa (T2 L g₁ g₂ m₁ m₂ fun _ => True) (absorb (firstArgs SC (.frame HDR) (.const 10)))
      (T2 L g₁ g₂ m₁ m₂ fun s => s.gpr .r0 = BitVec.ofNat 32 ((0 + (argVal L.E L.value (.const 10)).toNat) % 136)) := by
  have hd' : argVal L.E L.value (.frame HDR) = L.E + BitVec.ofNat 32 HDR := rfl
  have hkn : (argVal L.E L.value (.const 10)).toNat = 10 := rfl
  exact hL.kit.first_ct ha hb (scr_at L) (valid_frame (by decide)) (valid_const (by decide))
    (by rw [hd', hkn, hL.kit.frame_addr (by decide)]; exact .inl (frame_within _ (by decide)))
    (by rw [hd', hkn, hL.kit.frame_addr (by decide)]; exact hL.away_hdr.kwr)
    (by rw [hd', hkn]; exact hL.kit.frame_fit (by decide))

theorem nonce_ct (hL : L.Ok) (ha : Arguments L m₁) (hb : Arguments L m₂) :
    RelCT isa (T2 L g₁ g₂ m₁ m₂ fun _ => True) nonceHash (T2 L g₁ g₂ m₁ m₂ fun _ => True) := by
  have hk := hL.kit
  let P1 : Nat := (0 + (argVal L.E L.value (.const 10)).toNat) % 136
  obtain x2 := input_ct (g₁ := g₁) (g₂ := g₂) hL ha hb P1 (Nat.mod_lt _ (by decide)) (src := .caller 3 0)
    (len := .caller 4 0) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (R := L.CTX) (by simp [Lay.inputs])
    (by simp only [argVal, Lay.value, BitVec.add_zero]; exact ⟨0, (BitVec.add_zero _).symm, by simp⟩)
    (by simp only [argVal, Lay.value, BitVec.add_zero]; exact hL.nx)
  let P2 : Nat := (P1 + (argVal L.E L.value (.caller 4 0)).toNat) % 136
  obtain x3 := local_ct (g₁ := g₁) (g₂ := g₂) hL ha hb P2 (Nat.mod_lt _ (by decide)) (d := K) (k := 57)
    (by decide) (by decide) (by decide)
  let P3 : Nat := (P2 + (argVal L.E L.value (.const 57)).toNat) % 136
  obtain x4 := input_ct (g₁ := g₁) (g₂ := g₂) hL ha hb P3 (Nat.mod_lt _ (by decide)) (src := .caller 5 0)
    (len := LEN) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (R := L.MSG) (by simp [Lay.inputs])
    (by simp only [argVal, Lay.value, LEN, BitVec.add_zero]; exact ⟨0, (BitVec.add_zero _).symm, by simp⟩)
    (by simp only [argVal, Lay.value, LEN, BitVec.add_zero]; exact hL.nm)
  let P4 : Nat := (P3 + (argVal L.E L.value LEN).toNat) % 136
  exact (hk.zeroState_ct ha hb (scr_at L)).seq ((hdrAbs_ct hL ha hb).seq (x2.seq (x3.seq (x4.seq
    ((hk.padStep_ct ha hb (scr_at L) P4 (Nat.mod_lt _ (by decide))).seq
      (hk.sqzStep_ct ha hb (scr_at L) (by decide) (by decide)))))))

theorem chal_ct (hL : L.Ok) (ha : Arguments L m₁) (hb : Arguments L m₂) :
    RelCT isa (T2 L g₁ g₂ m₁ m₂ fun _ => True) chalHash (T2 L g₁ g₂ m₁ m₂ fun _ => True) := by
  have hk := hL.kit
  let P1 : Nat := (0 + (argVal L.E L.value (.const 10)).toNat) % 136
  obtain x2 := input_ct (g₁ := g₁) (g₂ := g₂) hL ha hb P1 (Nat.mod_lt _ (by decide)) (src := .caller 3 0)
    (len := .caller 4 0) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (R := L.CTX) (by simp [Lay.inputs])
    (by simp only [argVal, Lay.value, BitVec.add_zero]; exact ⟨0, (BitVec.add_zero _).symm, by simp⟩)
    (by simp only [argVal, Lay.value, BitVec.add_zero]; exact hL.nx)
  let P2 : Nat := (P1 + (argVal L.E L.value (.caller 4 0)).toNat) % 136
  obtain e0 : argVal L.E L.value (.caller 0 0) = L.out := by simp [argVal, Lay.value]
  have e57 : (argVal L.E L.value (.const 57)).toNat = 57 := rfl
  obtain x3 := hk.next_ct (g₁ := g₁) (g₂ := g₂) ha hb (scr_at L) P2 (Nat.mod_lt _ (by decide))
    (src := .caller 0 0) (len := .const 57) ⟨by decide, by decide⟩ (valid_const (by decide))
    (by rw [e0, e57]; exact .inr ⟨L.OUT, List.mem_append_right _ (out_in L), r0_within L⟩)
    (by rw [e0, e57]; exact hL.away_r0.kwr) (by rw [e0, e57]; have := hL.no; omega_using [this])
  let P3 : Nat := (P2 + (argVal L.E L.value (.const 57)).toNat) % 136
  obtain x4 := input_ct (g₁ := g₁) (g₂ := g₂) hL ha hb P3 (Nat.mod_lt _ (by decide)) (src := .caller 2 0)
    (len := .const 57) ⟨by decide, by decide⟩ (valid_const (by decide)) (R := L.PK) (by simp [Lay.inputs])
    (by simp only [argVal, Lay.value, BitVec.add_zero]; exact ⟨0, (BitVec.add_zero _).symm, by simp⟩)
    (by simp only [argVal, Lay.value, BitVec.add_zero]; have := hL.np; simp; omega_using [this])
  let P4 : Nat := (P3 + (argVal L.E L.value (.const 57)).toNat) % 136
  obtain x5 := input_ct (g₁ := g₁) (g₂ := g₂) hL ha hb P4 (Nat.mod_lt _ (by decide)) (src := .caller 5 0)
    (len := LEN) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (R := L.MSG) (by simp [Lay.inputs])
    (by simp only [argVal, Lay.value, LEN, BitVec.add_zero]; exact ⟨0, (BitVec.add_zero _).symm, by simp⟩)
    (by simp only [argVal, Lay.value, LEN, BitVec.add_zero]; exact hL.nm)
  let P5 : Nat := (P4 + (argVal L.E L.value LEN).toNat) % 136
  exact (hk.zeroState_ct ha hb (scr_at L)).seq ((hdrAbs_ct hL ha hb).seq (x2.seq (x3.seq (x4.seq (x5.seq
    ((hk.padStep_ct ha hb (scr_at L) P5 (Nat.mod_lt _ (by decide))).seq
      (hk.sqzStep_ct ha hb (scr_at L) (by decide) (by decide))))))))

/-! ## The scalar calls -/

/-- A call's arguments, from the slots the set-up gives them. -/
theorem slot_reg {args : List (Reg × Value)} {stk : List Value} {s : State} (h : Slots L.E L.value args stk s)
    {r : Reg} {v : Value} (hm : (r, v) ∈ args) : s.gpr r = argVal L.E L.value v := h.1 _ hm

theorem reduceR_ct (hL : L.Ok) (ha : Arguments L m₁) (hb : Arguments L m₂) :
    RelCT isa (T2 L g₁ g₂ m₁ m₂ fun _ => True)
      (callWith reduceRArgs "vg_ed448_scalar_reduce" Impl.Ed448.Arm.scalarReduce)
      (T2 L g₁ g₂ m₁ m₂ fun _ => True) := by
  have hk := hL.kit
  let args : List (Reg × Value) := [(.r0, .caller 0 57), (.r1, .frame HASH), (.r2, .caller SC 0)]
  obtain get : ∀ t, Slots L.E L.value args [] t → ReduceArgs L (L.out + BitVec.ofNat 32 57) (L.E + BitVec.ofNat 32 HASH) t := by
    intro t hs
    obtain h0 := slot_reg hs (r := .r0) (v := .caller 0 57) (by simp [args])
    obtain h1 := slot_reg hs (r := .r1) (v := .frame HASH) (by simp [args])
    obtain h2 := slot_reg hs (r := .r2) (v := .caller SC 0) (by simp [args])
    simp only [argVal, Lay.value, SC, BitVec.add_zero] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  obtain hO : Whole.Within (L.ob 57 57) (Whole.FR L.E) ∨ ∃ R ∈ L.outputs, Whole.Within (L.ob 57 57) R :=
    .inr ⟨L.OUT, out_in L, Lay.Ok.ob_within (by decide)⟩
  refine (hk.setup_ct ha hb args [] (by decide)
    (by simp only [args, List.forall_mem_cons]
        exact ⟨⟨by decide, by decide⟩, valid_frame (by decide), ⟨by decide, by decide⟩, fun _ h => nomatch h⟩)
    (by simp [args, preserved]) (by decide) (by simp)).seq ?_
  apply Shake.Kit.call_ct scalarReduce_ok scalarReduce_ct
    (fun t _ h => ⟨[L.fr HASH 114], [L.ob 57 57, L.SCR],
      reduce_pre hL (by rw [hL.ob_addr (by decide)]) (hL.ob_fit (by decide) (by decide))
        (hL.ob_stk (by decide) (by decide)) (hL.ob_scr (by decide)) (get t h),
      reduce_covers hO, reduce_writes hO⟩)
  · intro a b ar aw br bw hsp hg _
    exact ⟨hsp, hg (.r0, .caller 0 57) (by simp [args]), hg (.r1, .frame HASH) (by simp [args]),
      hg (.r2, .caller SC 0) (by simp [args])⟩
  · simp [args, linkRegs]
  · intro g m t hc hs
    exact WP.mono (reduce_call hc hL (by rw [hL.ob_addr (by decide)]) (hL.ob_fit (by decide) (by decide))
      (hL.ob_stk (by decide) (by decide)) (hL.ob_scr (by decide)) hO (get t hs)) fun _ ⟨hu, _⟩ => ⟨hu, trivial⟩

theorem reduceK_ct (hL : L.Ok) (ha : Arguments L m₁) (hb : Arguments L m₂) :
    RelCT isa (T2 L g₁ g₂ m₁ m₂ fun _ => True)
      (callWith reduceKArgs "vg_ed448_scalar_reduce" Impl.Ed448.Arm.scalarReduce)
      (T2 L g₁ g₂ m₁ m₂ fun _ => True) := by
  have hk := hL.kit
  let args : List (Reg × Value) := [(.r0, .frame K), (.r1, .frame HASH), (.r2, .caller SC 0)]
  obtain get : ∀ t, Slots L.E L.value args [] t → ReduceArgs L (L.E + BitVec.ofNat 32 K) (L.E + BitVec.ofNat 32 HASH) t := by
    intro t hs
    obtain h0 := slot_reg hs (r := .r0) (v := .frame K) (by simp [args])
    obtain h1 := slot_reg hs (r := .r1) (v := .frame HASH) (by simp [args])
    obtain h2 := slot_reg hs (r := .r2) (v := .caller SC 0) (by simp [args])
    simp only [argVal, Lay.value, SC, BitVec.add_zero] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  obtain hO : Whole.Within (L.fr K 57) (Whole.FR L.E) ∨ ∃ R ∈ L.outputs, Whole.Within (L.fr K 57) R :=
    .inl (frame_within _ (by decide))
  refine (hk.setup_ct ha hb args [] (by decide)
    (by simp only [args, List.forall_mem_cons]
        exact ⟨valid_frame (by decide), valid_frame (by decide), ⟨by decide, by decide⟩, fun _ h => nomatch h⟩)
    (by simp [args, preserved]) (by decide) (by simp)).seq ?_
  apply Shake.Kit.call_ct scalarReduce_ok scalarReduce_ct
    (fun t _ h => ⟨[L.fr HASH 114], [L.fr K 57, L.SCR],
      reduce_pre hL (by rw [hk.frame_addr (by decide)]) (hk.frame_fit (by decide))
        (fr_fr (by decide) (by decide) (by decide)) (hk.stack_scr (by decide)) (get t h),
      reduce_covers hO, reduce_writes hO⟩)
  · intro a b ar aw br bw hsp hg _
    exact ⟨hsp, hg (.r0, .frame K) (by simp [args]), hg (.r1, .frame HASH) (by simp [args]),
      hg (.r2, .caller SC 0) (by simp [args])⟩
  · simp [args, linkRegs]
  · intro g m t hc hs
    exact WP.mono (reduce_call hc hL (by rw [hk.frame_addr (by decide)]) (hk.frame_fit (by decide))
      (fr_fr (by decide) (by decide) (by decide)) (hk.stack_scr (by decide)) hO (get t hs))
      fun _ ⟨hu, _⟩ => ⟨hu, trivial⟩

/-- The multiplication's address in its slot of the frame, and the address `T`. -/
def SlotHeld (L : Lay) (fv : Bool) (T : BitVec 32) (t : State) : Prop :=
  t.mem.readW (State.addr L.E + BitVec.ofNat 64 Impl.Ed448.Arm.BASESLOT) 32 = t.syms (Impl.X448.Arm.mulName fv) ∧
    t.syms (Impl.X448.Arm.mulName fv) = T

theorem baseSlot_step (hL : L.Ok) {g : Reg → BitVec 32} {m : Mem} {T : BitVec 32} {t : State}
    (h : (Ctx L g m t ∧ BaseArgs L t) ∧ t.syms (Impl.X448.Arm.mulName fv) = T) :
    WP isa (.block (Impl.Ed448.Arm.baseSlot fv)) t fun u =>
      Ctx L g m u ∧ BaseArgs L u ∧ SlotHeld L fv T u :=
  WP.mono_syms (baseSlot_ok h.1.1 (by have := hL.top; omega_using [this])) fun u ⟨hu, _, hm, hg⟩ hyu =>
    ⟨hu, ⟨(hg .r0 (by decide) (by decide)).trans h.1.2.1, (hg .r1 (by decide) (by decide)).trans h.1.2.2.1,
      (hg .r2 (by decide) (by decide)).trans h.1.2.2.2⟩, hm, by rw [hyu]; exact h.2⟩

/-- The call of `vg_ed448_scalar_base`, the multiplication's address `T`
stored in the frame first. -/
theorem base_ct (hl : BaseCombOk) (hL : L.Ok) (ha : Arguments L m₁) (hb : Arguments L m₂) (T : BitVec 32)
    (hw₁ : Tbl L m₁) (hw₂ : Tbl L m₂) :
    RelCT isa (fun a b => (T2 L g₁ g₂ m₁ m₂ (fun _ => True) a b ∧
        a.syms (Impl.X448.Arm.mulName fv) = T ∧ b.syms (Impl.X448.Arm.mulName fv) = T) ∧
        a.syms VG.Impl.Ed448.Arm.combSym = L.T ∧ b.syms VG.Impl.Ed448.Arm.combSym = L.T)
      (baseCall fv) (T2 L g₁ g₂ m₁ m₂ fun _ => True) := by
  have hk := hL.kit
  let n := Impl.X448.Arm.mulName fv
  let args : List (Reg × Value) := [(.r0, .caller 0 0), (.r1, .caller 0 57), (.r2, .caller SC 0)]
  obtain get : ∀ t, Slots L.E L.value args [] t → BaseArgs L t := by
    intro t hs
    obtain h0 := slot_reg hs (r := .r0) (v := .caller 0 0) (by simp [args])
    obtain h1 := slot_reg hs (r := .r1) (v := .caller 0 57) (by simp [args])
    obtain h2 := slot_reg hs (r := .r2) (v := .caller SC 0) (by simp [args])
    simp only [argVal, Lay.value, SC, BitVec.add_zero] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  have hs := VG.Proof.Ed25519.Arm.Whole.keepSym VG.Impl.Ed448.Arm.combSym L.T (VG.Proof.Ed25519.Arm.Whole.keepSym n T
    (hk.setup_ct (g₁ := g₁) (g₂ := g₂) ha hb args [] (by decide)
    (by simp only [args, List.forall_mem_cons]
        exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, fun _ h => nomatch h⟩)
    (by simp [args, preserved]) (by decide) (by simp)))
  have hb' : RelCT isa (fun a b => a.sp = b.sp) (.block (Impl.Ed448.Arm.baseSlot fv)) (fun a b => a.sp = b.sp) :=
    VG.Proof.Ed25519.Arm.Whole.block_append_ct (xs := [.adrSym .r3 (Impl.X448.Arm.mulName fv)])
      (VG.Proof.Ed25519.Arm.Whole.quiet_block_ct _ (fun i hi s => by rw [List.mem_singleton.mp hi]; rfl))
      (VG.Proof.Ed25519.Arm.Whole.frame_store_ct Impl.Ed448.Arm.BASESLOT 0 .r3)
  have hm : RelCT isa (fun a b => ((Ctx L g₁ m₁ a ∧ BaseArgs L a) ∧ a.syms n = T) ∧
        ((Ctx L g₂ m₂ b ∧ BaseArgs L b) ∧ b.syms n = T))
      (.block (Impl.Ed448.Arm.baseSlot fv))
      (fun a b => (Ctx L g₁ m₁ a ∧ BaseArgs L a ∧ SlotHeld L fv T a) ∧
        (Ctx L g₂ m₂ b ∧ BaseArgs L b ∧ SlotHeld L fv T b)) :=
    Whole.rel_wp (hb'.mono (fun _ _ h => h.1.1.1.sp.trans h.2.1.1.sp.symm) (fun _ _ _ => trivial))
      (fun _ h => baseSlot_step hL h) (fun _ h => baseSlot_step hL h)
  have hc : RelCT isa (fun a b => ((Ctx L g₁ m₁ a ∧ BaseArgs L a ∧ SlotHeld L fv T a) ∧ a.syms VG.Impl.Ed448.Arm.combSym = L.T) ∧
        ((Ctx L g₂ m₂ b ∧ BaseArgs L b ∧ SlotHeld L fv T b) ∧ b.syms VG.Impl.Ed448.Arm.combSym = L.T))
      (.call "vg_ed448_scalar_base" (Impl.Ed448.Arm.scalarBaseSlot fv)) (T2 L g₁ g₂ m₁ m₂ fun _ => True) := by
    refine Whole.rel_wp ?_
      (fun t h => Whole.call_ok h.1.1 (scalarBaseS_ok hl) scalarBaseS_noFrames
        (baseS_pre hL h.1.1 h.1.2.1 h.1.2.2.1 h.2 (Ctx.tbl h.1.1 hL hw₁))
        (baseS_covers L) (base_writes L) fun v hv _ _ => ⟨hv, trivial⟩)
      (fun t h => Whole.call_ok h.1.1 (scalarBaseS_ok hl) scalarBaseS_noFrames
        (baseS_pre hL h.1.1 h.1.2.1 h.1.2.2.1 h.2 (Ctx.tbl h.1.1 hL hw₂))
        (baseS_covers L) (base_writes L) fun v hv _ _ => ⟨hv, trivial⟩)
    refine VG.Proof.Ed25519.Arm.Whole.callEx (scalarBaseS_ok hl) (scalarBaseS_ct hl) fun a b h => ?_
    obtain ⟨⟨⟨ca, ea, sla⟩, ya⟩, ⟨⟨cb, eb, slb⟩, yb⟩⟩ := h
    have pa := baseS_pre hL ca ea sla.1 ya (Ctx.tbl ca hL hw₁)
    have pb := baseS_pre hL cb eb slb.1 yb (Ctx.tbl cb hL hw₂)
    obtain ⟨cva, wa⟩ := Whole.CallReady.covers_state ca
      (⟨[L.ob 57 57, L.TB] ++ [baseSlotR L.E], [L.R0, L.SCR], pa, baseS_covers L, base_writes L⟩ :
        Whole.CallReady (baseSlotLocal fv) L.E L.inputs L.outputs a)
    obtain ⟨cvb, wb⟩ := Whole.CallReady.covers_state cb
      (⟨[L.ob 57 57, L.TB] ++ [baseSlotR L.E], [L.R0, L.SCR], pb, baseS_covers L, base_writes L⟩ :
        Whole.CallReady (baseSlotLocal fv) L.E L.inputs L.outputs b)
    refine ⟨_, _, _, _, pa, pb,
      Contract.slot_pub (k := scalarBaseLocal) (rd := [L.ob 57 57, L.TB]) (wr := [L.R0, L.SCR])
        (rd' := [L.ob 57 57, L.TB]) (wr' := [L.R0, L.SCR]) (r := baseSlotR L.E) (r' := baseSlotR L.E)
        ⟨?_, ?_, ?_, ?_, ?_⟩ ?_, cva, wa, cvb, wb⟩
    · show a.callEntry.gpr .r0 = b.callEntry.gpr .r0
      rw [State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide), ea.1, eb.1]
    · show a.callEntry.gpr .r1 = b.callEntry.gpr .r1
      rw [State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide), ea.2.1, eb.2.1]
    · show a.callEntry.gpr .r2 = b.callEntry.gpr .r2
      rw [State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide), ea.2.2, eb.2.2]
    · show a.callEntry.sp = b.callEntry.sp
      rw [State.callEntry_sp, State.callEntry_sp, ca.sp, cb.sp]
    · show a.callEntry.syms _ = b.callEntry.syms _
      rw [VG.Proof.Arm.call_syms (call_callEntry a), VG.Proof.Arm.call_syms (call_callEntry b), ya, yb]
    · show a.callEntry.syms _ = b.callEntry.syms _
      rw [VG.Proof.Arm.call_syms (call_callEntry a), VG.Proof.Arm.call_syms (call_callEntry b), sla.2, slb.2]
  exact hs.seq (((VG.Proof.Ed25519.Arm.Whole.keepSym VG.Impl.Ed448.Arm.combSym L.T hm).mono
    (fun _ _ h => ⟨⟨⟨⟨h.1.1.1.1, get _ h.1.1.1.2⟩, h.1.2.1⟩, ⟨⟨h.1.1.2.1, get _ h.1.1.2.2⟩, h.1.2.2⟩⟩, h.2⟩)
    (fun _ _ h => ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩)).seq hc)

theorem mulAdd_ct (hL : L.Ok) (ha : Arguments L m₁) (hb : Arguments L m₂) :
    RelCT isa (T2 L g₁ g₂ m₁ m₂ fun _ => True)
      (callWith mulAddArgs "vg_ed448_scalar_mul_add" Impl.Ed448.Arm.scalarMulAdd)
      (T2 L g₁ g₂ m₁ m₂ fun _ => True) := by
  have hk := hL.kit
  let args : List (Reg × Value) := [(.r0, .caller 0 57), (.r1, .caller 0 57), (.r2, .frame K), (.r3, .frame S)]
  obtain get : ∀ t, Slots L.E L.value args [.caller SC 0] t → MulArgs L t := by
    intro t hs
    obtain h0 := slot_reg hs (r := .r0) (v := .caller 0 57) (by simp [args])
    obtain h1 := slot_reg hs (r := .r1) (v := .caller 0 57) (by simp [args])
    obtain h2 := slot_reg hs (r := .r2) (v := .frame K) (by simp [args])
    obtain h3 := slot_reg hs (r := .r3) (v := .frame S) (by simp [args])
    obtain a0 := hs.2 0 (by simp)
    simp only [argVal, Lay.value, SC, BitVec.add_zero, List.getElem_cons_zero] at h0 h1 h2 h3 a0
    exact ⟨h0, h1, h2, h3, a0⟩
  refine (hk.setup_ct ha hb args [.caller SC 0] (by decide)
    (by simp only [args, List.forall_mem_cons]
        exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, valid_frame (by decide), valid_frame (by decide),
          fun _ h => nomatch h⟩)
    (by simp [args, preserved]) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨⟨by decide, by decide⟩, fun _ h => nomatch h⟩)).seq ?_
  apply Shake.Kit.call_ct scalarMulAdd_ok scalarMulAdd_ct
    (fun t he h => ⟨mulRd L, [L.ob 57 57, L.SCR], mul_pre hL he (get t h), mul_covers L, mul_writes L⟩)
  · intro a b ar aw br bw hsp hg ht
    exact ⟨hsp, hg (.r0, .caller 0 57) (by simp [args]), hg (.r1, .caller 0 57) (by simp [args]),
      hg (.r2, .frame K) (by simp [args]), hg (.r3, .frame S) (by simp [args]), ht 0 (by simp)⟩
  · simp [args, linkRegs]
  · intro g m t hc hs
    exact Whole.call_ok hc scalarMulAdd_ok mulAdd_noFrames (mul_pre hL hc.sp (get t hs)) (mul_covers L)
      (mul_writes L) fun v hv _ _ => ⟨hv, trivial⟩

theorem wipe_ct (hL : L.Ok) : RelCT isa (T2 L g₁ g₂ m₁ m₂ fun _ => True) (.block wipe)
    (T2 L g₁ g₂ m₁ m₂ fun _ => True) := by
  refine Whole.rel_wp ((Whole.zeroWords_ct 2 60).mono
    (fun _ _ h => h.1.1.sp.trans h.2.1.sp.symm) (fun _ _ _ => trivial)) ?_ ?_
  · intro t ⟨hc, _⟩; exact WP.mono (wipe_step hc hL) fun _ ⟨hu, _⟩ => ⟨hu, trivial⟩
  · intro t ⟨hc, _⟩; exact WP.mono (wipe_step hc hL) fun _ ⟨hu, _⟩ => ⟨hu, trivial⟩

/-! ## The body -/

theorem body_ct (hl : BaseCombOk) (hL : L.Ok) (ha : Arguments L m₁) (hb : Arguments L m₂) (T : BitVec 32)
    (hw₁ : Tbl L m₁) (hw₂ : Tbl L m₂) :
    RelCT isa (fun a b => (T2 L g₁ g₂ m₁ m₂ (fun _ => True) a b ∧
        a.syms (Impl.X448.Arm.mulName fv) = T ∧ b.syms (Impl.X448.Arm.mulName fv) = T) ∧
        a.syms VG.Impl.Ed448.Arm.combSym = L.T ∧ b.syms VG.Impl.Ed448.Arm.combSym = L.T)
      (body fv) (T2 L g₁ g₂ m₁ m₂ fun _ => True) := by
  obtain h : RelCT isa (T2 L g₁ g₂ m₁ m₂ fun _ => True) (.block (hdrAt 4 HDR)) (T2 L g₁ g₂ m₁ m₂ fun _ => True) :=
    (hL.kit.hdr_ct (g₁ := g₁) (g₂ := g₂) ha hb (j := 4) (off := HDR) (by decide) hL.cl (by decide)).mono
      (fun _ _ h => h) (fun _ _ h => ⟨⟨h.1.1, trivial⟩, ⟨h.2.1, trivial⟩⟩)
  let n := Impl.X448.Arm.mulName fv
  let c := VG.Impl.Ed448.Arm.combSym
  exact (Whole.keepSym c L.T (Whole.keepSym n T h)).seq ((Whole.keepSym c L.T (Whole.keepSym n T (seed_ct hL ha hb))).seq
    ((Whole.keepSym c L.T (Whole.keepSym n T (prune_ct hL))).seq
    ((Whole.keepSym c L.T (Whole.keepSym n T (nonce_ct hL ha hb))).seq
    ((Whole.keepSym c L.T (Whole.keepSym n T (reduceR_ct hL ha hb))).seq
    ((base_ct hl hL ha hb T hw₁ hw₂).seq ((chal_ct hL ha hb).seq ((reduceK_ct hL ha hb).seq
      ((mulAdd_ct hL ha hb).seq (wipe_ct hL)))))))))

end VG.Proof.Ed448.Arm.SignCached

end

end

/-! ### `Ed448.Arm.SignCached.Body`, which only this module used -/

section

/-!
# Ed448 signing with a cached public key on ARMv7: the body

`body_ok`: the steps (`Hash.lean`, `Calls.lean`) in order, each keeping
what the later ones read (the header of `dom4`, `s`, the prefix, `r` and
`R`), leave `Spec.Ed448.sign` in `out` (`Proof.Ed448.sign_pipeline`), given
the public key of the private key.
-/

@[expose] public section

namespace VG.Proof.Ed448.Arm.SignCached

open VG VG.Arm VG.Impl.Ed448.Arm.SignCached VG.Impl.Ed25519.Arm.Whole
open VG.Proof.Ed25519.Arm (Whole.Ctx Whole.FR Whole.Within)
open VG.Proof.Ed448.Arm.Shake (Kit Args argVal kWr kArgs hdrBytes frame_bytes)
open VG.Proof.Ed448 (BaseCombOk)

variable {fv : Bool}

variable {L : Lay} {g : Reg → BitVec 32} {m₀ : Mem} {t : State}

/-- The two halves of a 114-byte region. -/
theorem bytes_halves (m : Mem) (p : Addr) :
    Spec.Ed448.bytesAt m p 114 = Spec.Ed448.bytesAt m p 57 ++ Spec.Ed448.bytesAt m (p + BitVec.ofNat 64 57) 57 := by
  simp only [Proof.Ed448.bytesAt_eq]
  exact Proof.X25519.bytesAt_add m p 57 57

theorem drop57 (m : Mem) (p : Addr) :
    (Spec.Ed448.bytesAt m p 114).drop 57 = Spec.Ed448.bytesAt m (p + BitVec.ofNat 64 57) 57 := by
  rw [bytes_halves]
  exact List.drop_left' (by simp [Spec.Ed448.bytesAt])

theorem disj1 {D r₀ : Region} (h : D.Disjoint r₀) : ∀ r ∈ [r₀], D.Disjoint r := fun r hr => by
  rw [List.mem_singleton.mp hr]; exact h

theorem disj2 {D r₀ r₁ : Region} (h₀ : D.Disjoint r₀) (h₁ : D.Disjoint r₁) : ∀ r ∈ [r₀, r₁], D.Disjoint r :=
  fun r hr => by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h₀
    · rw [List.mem_singleton.mp hr]; exact h₁

theorem disj3 {D r₀ r₁ r₂ : Region} (h₀ : D.Disjoint r₀) (h₁ : D.Disjoint r₁) (h₂ : D.Disjoint r₂) :
    ∀ r ∈ [r₀, r₁, r₂], D.Disjoint r :=
  fun r hr => by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h₀
    · exact disj2 h₁ h₂ r hr

/-- Regions of the frame and of `out` that a step keeps. -/
theorem keep {D : Region} (h : Away L D) {ex : List Region} (hx : ∀ r ∈ ex, D.Disjoint r)
    {m m' : Mem} (hf : Frame (W L ex) m m') (hn : D.len ≤ 2 ^ 64) :
    Spec.Ed448.bytesAt m' D.base D.len = Spec.Ed448.bytesAt m D.base D.len := h.bytes hx hf hn

theorem body_ok (hl : BaseCombOk) (hc : Ctx L g m₀ t) (hL : L.Ok) (ha : Arguments L m₀)
    (hpk : Spec.Ed448.bytesAt m₀ (State.addr L.pk) 57 =
      Spec.Ed448.publicKey (Spec.Ed448.bytesAt m₀ (State.addr L.seed) 57)) (hw : Tbl L m₀)
    (hsy : t.syms VG.Impl.Ed448.Arm.combSym = L.T) :
    WP isa (body fv) t fun u => Ctx L g m₀ u ∧
      Spec.Ed448.bytesAt u.mem (State.addr L.out) 114 =
        Spec.Ed448.sign (Spec.Ed448.bytesAt m₀ (State.addr L.seed) 57)
          (Spec.Ed448.bytesAt m₀ (State.addr L.ctx) L.ctxLen.toNat)
          (Spec.Ed448.bytesAt m₀ (State.addr L.msg) L.len.toNat) := by
  have hk := hL.kit
  obtain n10 : (10 : Nat) ≤ 2 ^ 64 := by decide
  obtain n57 : (57 : Nat) ≤ 2 ^ 64 := by decide
  -- Regions kept, and the disjointness of each from what the steps write.
  obtain dHS : (L.fr HDR 10).Disjoint (L.fr S 114) := fr_fr (by decide) (by decide) (by decide)
  obtain dHS' : (L.fr HDR 10).Disjoint (L.fr S 57) := fr_fr (by decide) (by decide) (by decide)
  obtain dHH : (L.fr HDR 10).Disjoint (L.fr HASH 114) := fr_fr (by decide) (by decide) (by decide)
  obtain dHr : (L.fr HDR 10).Disjoint (L.ob 57 57) := (hL.ob_stk (by decide) (by decide)).symm
  obtain dHc : (L.fr HDR 10).Disjoint L.SCR := hk.stack_scr (by decide)
  obtain dHR : (L.fr HDR 10).Disjoint L.R0 :=
    (hL.ko.sub_left (Offset.sub_base _ (by decide : 236 + 10 ≤ 280))).sub_right (r0_sub L)
  obtain dKS : (L.fr K 57).Disjoint (L.fr S 57) := fr_fr (by decide) (by decide) (by decide)
  obtain dSH : (L.fr S 57).Disjoint (L.fr HASH 114) := fr_fr (by decide) (by decide) (by decide)
  obtain dSr : (L.fr S 57).Disjoint (L.ob 57 57) := (hL.ob_stk (by decide) (by decide)).symm
  obtain dSc : (L.fr S 57).Disjoint L.SCR := hk.stack_scr (by decide)
  obtain dSR : (L.fr S 57).Disjoint L.R0 :=
    (hL.ko.sub_left (Offset.sub_base _ (by decide : 122 + 57 ≤ 280))).sub_right (r0_sub L)
  have dSK : (L.fr S 57).Disjoint (L.fr K 57) := dKS.symm
  obtain drR : (L.ob 57 57).Disjoint L.R0 := Offset.disjoint_base _ (by decide) (by decide)
  obtain drc : (L.ob 57 57).Disjoint L.SCR := hL.ob_scr (by decide)
  obtain drH : (L.ob 57 57).Disjoint (L.fr HASH 114) := hL.ob_stk (by decide) (by decide)
  obtain drK : (L.ob 57 57).Disjoint (L.fr K 57) := hL.ob_stk (by decide) (by decide)
  obtain dRH : L.R0.Disjoint (L.fr HASH 114) :=
    ((hL.ko.sub_left (Offset.sub_base _ (by decide : 8 + 114 ≤ 280))).sub_right (r0_sub L)).symm
  obtain dRK : L.R0.Disjoint (L.fr K 57) :=
    ((hL.ko.sub_left (Offset.sub_base _ (by decide : 179 + 57 ≤ 280))).sub_right (r0_sub L)).symm
  obtain dRc : L.R0.Disjoint L.SCR := hL.oc.sub_left (r0_sub L)
  have dRr : L.R0.Disjoint (L.ob 57 57) := drR.symm
  have aH := hL.away_hdr
  have aS := hL.away_s
  obtain ar := hL.away_ob (o := 57) (l := 57) (by decide)
  have aR := hL.away_r0
  -- The header.
  refine WP.seq (WP.mono_syms (hdr_step hc hL ha) fun t1 ⟨hc1, hh1⟩ sy1 => ?_)
  -- `SHAKE256(seed)`, pruned.
  refine WP.seq (WP.mono_syms (seed_step hc1 hL ha) fun t2 ⟨hc2, hf2, hb2⟩ sy2 => ?_)
  obtain hh2 := keep aH (disj1 dHS) hf2 n10
  simp only at hh2
  refine WP.seq (WP.mono_syms (prune_step hc2 hL) fun t3 ⟨hc3, hf3, hs3⟩ sy3 => ?_)
  obtain hh3 := frame_bytes hf3 (D := L.fr HDR 10) (disj1 dHS') n10
  obtain hp3 := frame_bytes hf3 (D := L.fr K 57) (disj1 dKS) n57
  simp only at hh3 hp3
  obtain hpfx : Spec.Ed448.bytesAt t3.mem (State.addr L.E + BitVec.ofNat 64 K) 57 =
      (Spec.Sha3.shake256 (Spec.Ed448.bytesAt m₀ (State.addr L.seed) 57) 114).drop 57 := by
    rw [hp3, ← hb2, drop57, Offset.add_add]; rfl
  rw [hb2] at hs3
  -- The nonce's hash, and `r`.
  refine WP.seq (WP.mono_syms (nonce_step hc3 hL ha (by rw [hh3, hh2, hh1])) fun t4 ⟨hc4, hf4, hb4⟩ sy4 => ?_)
  obtain hh4 := keep aH (disj1 dHH) hf4 n10
  obtain hs4 := keep aS (disj1 dSH) hf4 n57
  simp only at hh4 hs4
  rw [hpfx] at hb4
  refine WP.seq (WP.mono_syms (reduceR_step hc4 hL ha) fun t5 ⟨hc5, hf5, hr5⟩ sy5 => ?_)
  obtain hh5 := keep aH (disj2 dHr dHc) hf5 n10
  obtain hs5 := keep aS (disj2 dSr dSc) hf5 n57
  simp only at hh5 hs5
  rw [hb4] at hr5
  -- `R`.
  refine WP.seq (WP.mono (base_step hl hc5 hL ha hw (by rw [sy5, sy4, sy3, sy2, sy1]; exact hsy))
    fun t6 ⟨hc6, hf6, hR6⟩ => ?_)
  obtain hh6 := keep aH (disj3 (fr_fr (by decide) (by decide) (by decide)) dHR dHc) hf6 n10
  obtain hs6 := keep aS (disj3 (fr_fr (by decide) (by decide) (by decide)) dSR dSc) hf6 n57
  obtain hr6 := keep ar (disj3 (hL.ob_stk (by decide) (by decide)) drR drc) hf6 n57
  simp only at hh6 hs6 hr6
  rw [hr5] at hR6 hr6
  -- The challenge's hash, and `k`.
  refine WP.seq (WP.mono (chal_step hc6 hL ha (by rw [hh6, hh5, hh4, hh3, hh2, hh1]))
    fun t7 ⟨hc7, hf7, hb7⟩ => ?_)
  obtain hs7 := keep aS (disj1 dSH) hf7 n57
  obtain hr7 := keep ar (disj1 drH) hf7 n57
  obtain hR7 := keep aR (disj1 dRH) hf7 n57
  simp only at hs7 hr7 hR7
  rw [hR6] at hb7
  refine WP.seq (WP.mono (reduceK_step hc7 hL ha) fun t8 ⟨hc8, hf8, hk8⟩ => ?_)
  obtain hs8 := keep aS (disj2 dSK dSc) hf8 n57
  obtain hr8 := keep ar (disj2 drK drc) hf8 n57
  obtain hR8 := keep aR (disj2 dRK dRc) hf8 n57
  simp only at hs8 hr8 hR8
  rw [hb7] at hk8
  -- `S`.
  refine WP.seq (WP.mono (mulAdd_step hc8 hL ha) fun t9 ⟨hc9, hf9, hS9⟩ => ?_)
  obtain hR9 := keep aR (disj2 dRr dRc) hf9 n57
  simp only at hR9
  -- The locals, cleared.
  refine WP.mono (wipe_step hc9 hL) fun u ⟨hu, hw⟩ => ⟨hu, ?_⟩
  rw [hw, bytes_halves, hR9, hR8, hR7, hR6, hS9, hr8, hr7, hr6, hk8, hs8, hs7, hs6, hs5, hs4]
  exact Proof.Ed448.sign_pipeline _ _ _ _ _ hpk hs3

end VG.Proof.Ed448.Arm.SignCached

end

end

/-!
# Ed448 signing with a cached public key on ARMv7: the whole function

`signLocal`, the contract the proof is written against; `signCached_ok`, the
frame (`Whole.wrap_ok`) around the body; `signCached_ct`, constant time
(`Whole.wrap_ct`, from `body_ct`); and `signCached_verified`, against
`Spec.Ed448.signCachedContract Arm.abi 280`, given the reference ladder's
agreement with the specification (`BaseCombOk`), which only the
registration file supplies.
-/

@[expose] public section

namespace VG.Proof.Ed448.Arm.SignCached

open VG VG.Arm VG.Impl.Ed448.Arm.SignCached VG.Impl.Ed25519.Arm.Whole
open VG.Proof.Ed25519.Arm (Whole.base Whole.base_addr Whole.base_top Whole.stack Whole.Saved Whole.entered
  Whole.saved_ctx Whole.saved_words Whole.saved_frame Whole.bodyRd Whole.bodyWr Whole.wrap_ok Whole.wrap_ct
  Whole.originalWord Whole.Ctx)
open VG.Proof.Ed448 (BaseCombOk)

variable {fv : Bool}

/-- `vg_ed448_sign_cached(out = r0, seed = r1, pk = r2, context = r3,
ctxlen = [sp], message = [sp, #4], len = [sp, #8], scratch = [sp, #12])`, with
280 bytes of stack. -/
def signLocal0 : Contract isa where
  pre s :=
    let out : Region := ⟨State.addr (s.gpr .r0), 114⟩
    let seed : Region := ⟨State.addr (s.gpr .r1), 57⟩
    let pk : Region := ⟨State.addr (s.gpr .r2), 57⟩
    let ctx : Region := ⟨State.addr (s.gpr .r3), (stackArg s 0).toNat⟩
    let msg : Region := ⟨State.addr (stackArg s 1), (stackArg s 2).toNat⟩
    let scr : Region := ⟨State.addr (stackArg s 3), 8192⟩
    let args : Region := ⟨State.addr s.sp, 16⟩
    let stk : Region := ⟨State.addr s.sp - 280, 280⟩
    s.rd = [seed, pk, ctx, msg, args] ∧ s.wr = [out, scr] ∧
      out.Disjoint scr ∧ seed.Disjoint out ∧ seed.Disjoint scr ∧ pk.Disjoint out ∧ pk.Disjoint scr ∧
      ctx.Disjoint out ∧ ctx.Disjoint scr ∧ msg.Disjoint out ∧ msg.Disjoint scr ∧
      args.Disjoint out ∧ args.Disjoint scr ∧
      stk.Disjoint out ∧ stk.Disjoint seed ∧ stk.Disjoint pk ∧ stk.Disjoint ctx ∧ stk.Disjoint msg ∧
      stk.Disjoint scr ∧
      (s.gpr .r0).toNat + 114 ≤ 2 ^ 32 ∧ (s.gpr .r1).toNat + 57 ≤ 2 ^ 32 ∧ (s.gpr .r2).toNat + 57 ≤ 2 ^ 32 ∧
      (s.gpr .r3).toNat + (stackArg s 0).toNat ≤ 2 ^ 32 ∧ (stackArg s 1).toNat + (stackArg s 2).toNat ≤ 2 ^ 32 ∧
      (stackArg s 3).toNat + 8192 ≤ 2 ^ 32 ∧ 280 ≤ s.sp.toNat ∧ s.sp.toNat + 16 ≤ 2 ^ 32 ∧
      (stackArg s 0).toNat ≤ 255 ∧
      Spec.Ed448.bytesAt s.mem (State.addr (s.gpr .r2)) 57 =
        Spec.Ed448.publicKey (Spec.Ed448.bytesAt s.mem (State.addr (s.gpr .r1)) 57)
  post s t := Spec.Ed448.bytesAt t.mem (State.addr (s.gpr .r0)) 114 = Spec.Ed448.sign
    (Spec.Ed448.bytesAt s.mem (State.addr (s.gpr .r1)) 57)
    (Spec.Ed448.bytesAt s.mem (State.addr (s.gpr .r3)) (stackArg s 0).toNat)
    (Spec.Ed448.bytesAt s.mem (State.addr (stackArg s 1)) (stackArg s 2).toNat)
  pub s t := s.sp = t.sp ∧ s.gpr .r0 = t.gpr .r0 ∧ s.gpr .r1 = t.gpr .r1 ∧ s.gpr .r2 = t.gpr .r2 ∧
    s.gpr .r3 = t.gpr .r3 ∧ stackArg s 0 = stackArg t 0 ∧ stackArg s 1 = stackArg t 1 ∧
    stackArg s 2 = stackArg t 2 ∧ stackArg s 3 = stackArg t 3

def signLocal : Contract isa where
  pre s :=
    let out : Region := ⟨State.addr (s.gpr .r0), 114⟩
    let seed : Region := ⟨State.addr (s.gpr .r1), 57⟩
    let pk : Region := ⟨State.addr (s.gpr .r2), 57⟩
    let ctx : Region := ⟨State.addr (s.gpr .r3), (stackArg s 0).toNat⟩
    let msg : Region := ⟨State.addr (stackArg s 1), (stackArg s 2).toNat⟩
    let scr : Region := ⟨State.addr (stackArg s 3), 8192⟩
    let args : Region := ⟨State.addr s.sp, 16⟩
    let stk : Region := ⟨State.addr s.sp - 280, 280⟩
    let tb : Region := TBL (s.syms VG.Impl.Ed448.Arm.combSym)
    s.rd = [seed, pk, ctx, msg, args, tb] ∧ s.wr = [out, scr] ∧
      out.Disjoint scr ∧ seed.Disjoint out ∧ seed.Disjoint scr ∧ pk.Disjoint out ∧ pk.Disjoint scr ∧
      ctx.Disjoint out ∧ ctx.Disjoint scr ∧ msg.Disjoint out ∧ msg.Disjoint scr ∧
      args.Disjoint out ∧ args.Disjoint scr ∧
      stk.Disjoint out ∧ stk.Disjoint seed ∧ stk.Disjoint pk ∧ stk.Disjoint ctx ∧ stk.Disjoint msg ∧
      stk.Disjoint scr ∧
      (s.gpr .r0).toNat + 114 ≤ 2 ^ 32 ∧ (s.gpr .r1).toNat + 57 ≤ 2 ^ 32 ∧ (s.gpr .r2).toNat + 57 ≤ 2 ^ 32 ∧
      (s.gpr .r3).toNat + (stackArg s 0).toNat ≤ 2 ^ 32 ∧ (stackArg s 1).toNat + (stackArg s 2).toNat ≤ 2 ^ 32 ∧
      (stackArg s 3).toNat + 8192 ≤ 2 ^ 32 ∧ 280 ≤ s.sp.toNat ∧ s.sp.toNat + 16 ≤ 2 ^ 32 ∧
      (stackArg s 0).toNat ≤ 255 ∧
      Spec.Ed448.bytesAt s.mem (State.addr (s.gpr .r2)) 57 =
        Spec.Ed448.publicKey (Spec.Ed448.bytesAt s.mem (State.addr (s.gpr .r1)) 57) ∧
      (s.syms VG.Impl.Ed448.Arm.combSym).toNat + 1792 ≤ 2 ^ 32 ∧
      (∀ j < 224, s.mem.readW (State.addr (s.syms VG.Impl.Ed448.Arm.combSym) + BitVec.ofNat 64 (8 * j)) 64 =
        VG.Impl.Ed448.Arm.combWord j) ∧
      tb.Disjoint out ∧ tb.Disjoint scr ∧ tb.Disjoint stk
  post s t := Spec.Ed448.bytesAt t.mem (State.addr (s.gpr .r0)) 114 = Spec.Ed448.sign
    (Spec.Ed448.bytesAt s.mem (State.addr (s.gpr .r1)) 57)
    (Spec.Ed448.bytesAt s.mem (State.addr (s.gpr .r3)) (stackArg s 0).toNat)
    (Spec.Ed448.bytesAt s.mem (State.addr (stackArg s 1)) (stackArg s 2).toNat)
  pub s t := s.sp = t.sp ∧ s.gpr .r0 = t.gpr .r0 ∧ s.gpr .r1 = t.gpr .r1 ∧ s.gpr .r2 = t.gpr .r2 ∧
    s.gpr .r3 = t.gpr .r3 ∧ stackArg s 0 = stackArg t 0 ∧ stackArg s 1 = stackArg t 1 ∧
    stackArg s 2 = stackArg t 2 ∧ stackArg s 3 = stackArg t 3 ∧ s.syms VG.Impl.Ed448.Arm.combSym = t.syms VG.Impl.Ed448.Arm.combSym

def lay (s : State) : Lay :=
  ⟨s.gpr .r0, s.gpr .r1, s.gpr .r2, s.gpr .r3, stackArg s 0, stackArg s 1, stackArg s 2, stackArg s 3,
    Whole.base s, s.syms VG.Impl.Ed448.Arm.combSym⟩

section
variable {s : State} (h : signLocal.pre s)
include h

theorem entry_below : 280 ≤ s.sp.toNat := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hb, _⟩ := h
  exact hb

/-- The table's facts, at the end of the precondition. -/
theorem entry_tblF : (s.syms VG.Impl.Ed448.Arm.combSym).toNat + 1792 ≤ 2 ^ 32 ∧
    (∀ j < 224, s.mem.readW (State.addr (s.syms VG.Impl.Ed448.Arm.combSym) + BitVec.ofNat 64 (8 * j)) 64 =
      VG.Impl.Ed448.Arm.combWord j) ∧
    (TBL (s.syms VG.Impl.Ed448.Arm.combSym)).Disjoint ⟨State.addr (s.gpr .r0), 114⟩ ∧
    (TBL (s.syms VG.Impl.Ed448.Arm.combSym)).Disjoint ⟨State.addr (stackArg s 3), 8192⟩ ∧
    (TBL (s.syms VG.Impl.Ed448.Arm.combSym)).Disjoint ⟨State.addr s.sp - 280, 280⟩ :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem entry_top : s.sp.toNat + 16 ≤ 2 ^ 32 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ht, _⟩ := h
  exact ht

theorem original_args : (lay s).ORIG = ⟨State.addr s.sp, 16⟩ := by
  unfold Lay.ORIG lay
  rw [Whole.base_addr (entry_below h)]
  congr 1
  rw [show (280 : Addr) = BitVec.ofNat 64 280 from rfl, BitVec.sub_add_cancel]

theorem stack_eq : Whole.stack s = ⟨State.addr s.sp - 280, 280⟩ := by
  unfold Whole.stack
  rw [Whole.base_addr (entry_below h)]

theorem entry_writes : ∀ r ∈ s.wr, (Whole.stack s).Disjoint r := by
  obtain hs := stack_eq h
  obtain ⟨_, hw, _, _, _, _, _, _, _, _, _, _, _, ko, _, _, _, _, kc, _⟩ := h
  intro r hr
  rw [hw] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rw [hs]
  rcases hr with rfl | rfl
  · exact ko
  · exact kc

theorem lay_ok : (lay s).Ok := by
  obtain hb := entry_below h
  obtain ht := entry_top h
  obtain ho := original_args h
  obtain hs : (lay s).STK = ⟨State.addr s.sp - 280, 280⟩ := by
    unfold Lay.STK; rw [show State.addr (lay s).E = State.addr (Whole.base s) from rfl, Whole.base_addr hb]
  obtain ⟨tf, _, tout, tscr, tstk⟩ := entry_tblF h
  obtain ⟨_, _, oc, eo, ec, po, pc, xo, xc, mo, mc, ao, ac, ko, ke, kp, kx, km, kc, no, ne, np, nx, nm, nc,
    _, _, cl, _⟩ := h
  refine ⟨?_, by change (stackArg s 0).toNat < 256; omega_arith, oc, eo, ec, po, pc, xo, xc, mo, mc,
    by rw [ho]; exact ao, by rw [ho]; exact ac, by rw [hs]; exact ko, by rw [hs]; exact ke,
    by rw [hs]; exact kp, by rw [hs]; exact kx, by rw [hs]; exact km, by rw [hs]; exact kc,
    no, ne, np, nx, nm, nc, tf, tout, tscr, by rw [hs]; exact tstk⟩
  have := Whole.base_top hb
  change (Whole.base s).toNat + 296 ≤ 2 ^ 32
  omega_arith

theorem entry_regions : (lay s).inputs = Whole.bodyRd s ∧ (lay s).outputs = s.wr := by
  simp only [Lay.inputs, original_args h]
  simp only [Whole.bodyRd, h.1, Lay.outputs, h.2.1, Lay.SEED, Lay.PK, Lay.CTX, Lay.MSG, Lay.OUT, Lay.SCR,
    Lay.ARGS, Lay.TB, lay, List.cons_append, List.nil_append]
  exact ⟨trivial, trivial⟩

theorem entry_ctx {p : State} (hp : Whole.Saved (Whole.entered s) 6 p) :
    Ctx (lay s) s.gpr p.mem (p.withRegions (Whole.bodyRd s) (Whole.bodyWr s)) := by
  obtain hc := Whole.saved_ctx hp
  change Whole.Ctx (Whole.base s) s.gpr p.mem (lay s).inputs (lay s).outputs _
  rw [(entry_regions h).1, (entry_regions h).2]
  exact hc

/-- The table at the body's entry. -/
theorem entry_tbl {p : State} (hp : Whole.Saved (Whole.entered s) 6 p) : Tbl (lay s) p.mem := fun j hj => by
  obtain hf := Whole.saved_frame (entry_below h) hp
  obtain ⟨_, hw, _, _, tstk⟩ := entry_tblF h
  rw [← hw j hj]
  refine hf.readW (r := TBL (s.syms VG.Impl.Ed448.Arm.combSym))
    (Offset.contains_base _ (by omega_using [hj]) (by omega_using [hj])) ?_ (by decide)
  intro r hr
  rw [List.mem_singleton.mp hr, stack_eq h]
  exact tstk

/-- The caller's stack argument `j - 6`, at `E + 248 + 4 j`, where the caller put it. -/
theorem caller_word {p : State} (hp : Whole.Saved (Whole.entered s) 6 p) {j : Nat} (hj : 10 ≤ j) (hj' : j < 12) :
    p.mem.readW (State.addr (Whole.base s) + BitVec.ofNat 64 (248 + 4 * j)) 32 = stackArg s (j - 8) := by
  obtain hb := entry_below h
  obtain ht := entry_top h
  obtain hf := Whole.saved_frame hb hp
  obtain hbt := Whole.base_top hb
  obtain ea : State.addr (Whole.base s) + BitVec.ofNat 64 (248 + 4 * j) =
      State.addr (s.sp + BitVec.ofNat 32 (4 * (j - 8))) := by
    rw [addr_add (by omega_arith), Whole.base_addr hb, show 248 + 4 * j = 280 + 4 * (j - 8) by omega_arith,
      ← BitVec.ofNat_add_ofNat, ← BitVec.add_assoc, show (280 : Addr) = BitVec.ofNat 64 280 from rfl,
      BitVec.sub_add_cancel]
  rw [hf.readW (r := ⟨State.addr (Whole.base s) + BitVec.ofNat 64 (248 + 4 * j), 4⟩) (Region.contains_self _ _)
    (by
      rintro r hr
      rw [List.mem_singleton.mp hr]
      exact Offset.disjoint_base _ (by omega_arith) (by omega_arith)) (by decide), ea]
  rfl

theorem entry_args {p : State} (hp : Whole.Saved (Whole.entered s) 6 p) : Arguments (lay s) p.mem := by
  obtain hb := entry_below h
  obtain ht := entry_top h
  intro j hj
  obtain ⟨hj12, hj | hj⟩ := hj
  · have hw := Whole.saved_words hb (by decide : 6 ≤ 6) (by omega_arith) hp hj
    obtain he : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega_arith
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simpa only [Whole.originalWord, Impl.Ed25519.Arm.Whole.argReg, Nat.reduceLT, ite_true, ite_false,
        Nat.reduceSub, Nat.reduceMul, Nat.mul_zero, BitVec.add_zero, Lay.value, lay, stackArg, stackArgAddr] using hw
  · have he : j = 10 ∨ j = 11 := by omega_arith
    rcases he with rfl | rfl
    · exact caller_word h hp (by decide) (by decide)
    · exact caller_word h hp (by decide) (by decide)

theorem entry_read : ∀ j < 6, 4 ≤ j →
    InRegions (s.rd ++ s.wr) (State.addr (s.sp + BitVec.ofNat 32 (4 * (j - 4)))) 4 := by
  obtain ht := entry_top h
  intro j hj h4
  refine ⟨⟨State.addr s.sp, 16⟩, List.mem_append_left _ (by rw [h.1]; simp), ?_⟩
  rw [addr_add (by have := s.sp.isLt; omega_arith)]
  exact Offset.contains_base _ (d := 4 * (j - 4)) (by omega_arith) (by omega_arith)

theorem entry_input {m : Mem} (hf : Frame [Whole.stack s] s.mem m) {r : Region} (hr : r ∈ s.rd)
    (hn : r.len ≤ 2 ^ 64) :
    Spec.Ed448.bytesAt m r.base r.len = Spec.Ed448.bytesAt s.mem r.base r.len := by
  unfold Spec.Ed448.bytesAt
  refine List.map_congr_left fun i hi => hf.bytes ?_ hn (List.mem_range.mp hi)
  rintro R hR
  rw [List.mem_singleton.mp hR, stack_eq h]
  have tk := (entry_tblF h).2.2.2.2
  obtain ⟨hrd, _, _, _, _, _, _, _, _, _, _, _, _, _, ke, kp, kx, km, _⟩ := h
  rw [hrd] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ke.symm
  · exact kp.symm
  · exact kx.symm
  · exact km.symm
  · exact Offset.base_disjoint_below _ (n := 280) (k := 16) (by decide)
  · exact tk

theorem entry_key {p : State} (hp : Whole.Saved (Whole.entered s) 6 p) :
    Spec.Ed448.bytesAt p.mem (State.addr (lay s).pk) 57 =
      Spec.Ed448.publicKey (Spec.Ed448.bytesAt p.mem (State.addr (lay s).seed) 57) := by
  obtain hk : Spec.Ed448.bytesAt s.mem (State.addr (s.gpr .r2)) 57 =
      Spec.Ed448.publicKey (Spec.Ed448.bytesAt s.mem (State.addr (s.gpr .r1)) 57) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hk, _⟩ := h
    exact hk
  obtain hf := Whole.saved_frame (entry_below h) hp
  obtain hp' := entry_input h hf (r := ⟨State.addr (s.gpr .r2), 57⟩) (by rw [h.1]; simp) (by change 57 ≤ 2 ^ 64; decide)
  obtain hs' := entry_input h hf (r := ⟨State.addr (s.gpr .r1), 57⟩) (by rw [h.1]; simp) (by change 57 ≤ 2 ^ 64; decide)
  change Spec.Ed448.bytesAt p.mem (State.addr (s.gpr .r2)) 57 =
    Spec.Ed448.publicKey (Spec.Ed448.bytesAt p.mem (State.addr (s.gpr .r1)) 57)
  simp only at hp' hs'
  rw [hp', hs']
  exact hk

end

theorem body_noFrames : (body fv).noFrames = true := by
  simp only [body, seedHash, prune, nonceHash, chalHash, Impl.Ed448.Arm.Shake.zeroState,
    Impl.Ed448.Arm.Shake.absorb, Impl.Ed448.Arm.Shake.pad, Impl.Ed448.Arm.Shake.squeeze, callWith, baseCall,
    Code.noFrames, Bool.and_self]
  rw [PublicKey.absorb_noFrames, PublicKey.pad_noFrames, PublicKey.squeeze_noFrames, reduce_noFrames,
    VG.Proof.Ed448.Arm.scalarBaseS_noFrames, mulAdd_noFrames]
  rfl

theorem signCached_ok (hl : BaseCombOk) {s : State} (h : signLocal.pre s) :
    WP isa (code fv) s fun u => abiPreserved s u ∧ signLocal.post s u := by
  obtain hw := Whole.wrap_ok (body_noFrames (fv := fv)) (by decide : 6 ≤ 6) (entry_below h)
    (by have := entry_top h; omega_arith) (entry_read h) (entry_writes h)
    (P := fun m m' _ => Spec.Ed448.bytesAt m' (State.addr (s.gpr .r0)) 114 = Spec.Ed448.sign
      (Spec.Ed448.bytesAt m (State.addr (s.gpr .r1)) 57)
      (Spec.Ed448.bytesAt m (State.addr (s.gpr .r3)) (stackArg s 0).toNat)
      (Spec.Ed448.bytesAt m (State.addr (stackArg s 1)) (stackArg s 2).toNat))
    (fun p hp => WP.mono (body_ok hl (entry_ctx h hp) (lay_ok h) (entry_args h hp) (entry_key h hp)
        (entry_tbl h hp) (congrFun hp.step.syms _))
      fun u ⟨hu, ho⟩ => ⟨by
        change Whole.Ctx (Whole.base s) s.gpr p.mem (lay s).inputs (lay s).outputs u at hu
        rw [(entry_regions h).1, (entry_regions h).2] at hu
        exact hu, ho⟩)
    (hP := fun _ m₁ m₂ _ hf hp => by
      have e : Spec.Ed448.bytesAt m₂ (State.addr (s.gpr .r0)) 114 = Spec.Ed448.bytesAt m₁ (State.addr (s.gpr .r0)) 114 := by
        unfold Spec.Ed448.bytesAt
        refine List.map_congr_left fun i hi => hf.bytes (R := ⟨State.addr (s.gpr .r0), 114⟩) ?_
          (by change 114 ≤ 2 ^ 64; decide) (List.mem_range.mp hi)
        rintro r hr
        rw [List.mem_singleton.mp hr]
        exact (entry_writes h _ (by rw [h.2.1]; simp)).symm
      show Spec.Ed448.bytesAt m₂ _ _ = _
      rw [e]; exact hp)
  refine WP.mono hw fun u ⟨hu, m, hf, hp⟩ => ⟨hu, ?_⟩
  obtain e1 := entry_input h hf (r := ⟨State.addr (s.gpr .r1), 57⟩) (by rw [h.1]; simp) (by change 57 ≤ 2 ^ 64; decide)
  obtain e3 := entry_input h hf (r := ⟨State.addr (s.gpr .r3), (stackArg s 0).toNat⟩) (by rw [h.1]; simp)
    (by change (stackArg s 0).toNat ≤ 2 ^ 64; have := (stackArg s 0).isLt; omega_arith)
  obtain e5 := entry_input h hf (r := ⟨State.addr (stackArg s 1), (stackArg s 2).toNat⟩) (by rw [h.1]; simp)
    (by change (stackArg s 2).toNat ≤ 2 ^ 64; have := (stackArg s 2).isLt; omega_arith)
  change Spec.Ed448.bytesAt u.mem (State.addr (s.gpr .r0)) 114 = _
  simp only at e1 e3 e5
  rw [hp, e1, e3, e5]

theorem lay_eq {s t : State} (hp : signLocal.pub s t) : lay s = lay t := by
  obtain ⟨sp, h0, h1, h2, h3, a0, a1, a2, a3, hy⟩ := hp
  simp only [lay, Whole.base, sp, h0, h1, h2, h3, a0, a1, a2, a3, hy]

/-- `signLocal`'s public relation, and the same field multiplication's
address, which `vg_ed448_scalar_base` calls by it. -/
def signPub (fv : Bool) (s t : State) : Prop :=
  signLocal.pub s t ∧ s.syms (Impl.X448.Arm.mulName fv) = t.syms (Impl.X448.Arm.mulName fv)

/-- `signLocal`, for runs with the same multiplication's address. -/
def signLocalF (fv : Bool) : Contract isa := { signLocal with pub := signPub fv }

theorem signCached_ct (hl : BaseCombOk) : ConstantTime isa signLocal.pre (signPub fv) (code fv) := by
  refine Whole.wrap_ct (by decide : 6 ≤ 6) (fun _ _ hp => hp.1.1) (fun _ hs => entry_below hs)
    (fun _ hs => by have := entry_top hs; omega_arith) (fun _ hs => entry_read hs) ?_ ?_
  · intro s hs p hp
    exact WP.mono (body_ok hl (entry_ctx hs hp) (lay_ok hs) (entry_args hs hp) (entry_key hs hp)
      (entry_tbl hs hp) (congrFun hp.step.syms _)) fun _ _ => trivial
  · intro s t hs ht ⟨hp, hy⟩
    rintro a b ta tb a' b' ⟨p, q, hpa, hqb, rfl, rfl⟩ ea eb
    obtain he := lay_eq hp
    obtain hq : Ctx (lay s) t.gpr q.mem (q.withRegions (Whole.bodyRd t) (Whole.bodyWr t)) :=
      he ▸ entry_ctx ht hqb
    obtain hqa : Arguments (lay s) q.mem := he ▸ entry_args ht hqb
    obtain hqw : Tbl (lay s) q.mem := he ▸ entry_tbl ht hqb
    exact ⟨(body_ct hl (lay_ok hs) (entry_args hs hpa) hqa (s.syms (Impl.X448.Arm.mulName fv))
      (entry_tbl hs hpa) hqw _ _ _ _ _ _
      ⟨⟨⟨⟨entry_ctx hs hpa, trivial⟩, ⟨hq, trivial⟩⟩, by show p.syms _ = _; rw [hpa.step.syms]; rfl,
        by show q.syms _ = _; rw [hqb.step.syms, hy]; rfl⟩, congrFun hpa.step.syms _,
        (congrFun hqb.step.syms _).trans hp.2.2.2.2.2.2.2.2.2.symm⟩ ea eb).1, trivial⟩

/-! ## The contract -/

def satSeed : List Byte := Spec.Ed448.bytesAt (fun _ => 0) 0x2000 57
def satKey : List Byte := Spec.Ed448.publicKey satSeed

theorem satKey_length : satKey.length = 57 := by
  simp only [satKey, Spec.Ed448.publicKey, Spec.Ed448.encodePoint, Spec.Ed448.encodeLE, List.length_map,
    List.length_range]

/-- The public key at `0x3000`, `scratch`'s address `0x10000` as the fourth
argument on the stack, and 0 elsewhere. -/
def satMem (a : Addr) : Byte :=
  if a = 0x900E then 1 else if a.toNat < 0x3000 ∨ 0x3039 ≤ a.toNat then 0 else satKey[a.toNat - 0x3000]?.getD 0

theorem sat_seed : Spec.Ed448.bytesAt satMem 0x2000 57 = satSeed := by
  unfold satSeed Spec.Ed448.bytesAt
  apply List.map_congr_left
  intro i hi
  obtain hi' := List.mem_range.mp hi
  obtain ha : ((0x2000 : Addr) + BitVec.ofNat 64 i).toNat = 0x2000 + i := by
    change (0x2000 + i % 2 ^ 64) % 2 ^ 64 = 0x2000 + i
    omega_arith
  obtain hne : (0x2000 : Addr) + BitVec.ofNat 64 i ≠ 0x900E := fun h => by
    have := congrArg BitVec.toNat h; rw [ha] at this; simp at this; omega_arith
  simp only [satMem, hne, ↓reduceIte, ha, show 0x2000 + i < 0x3000 from by omega_arith, true_or]

theorem sat_key : Spec.Ed448.bytesAt satMem 0x3000 57 = satKey := by
  apply List.ext_getElem
  · simp only [Spec.Ed448.bytesAt, List.length_map, List.length_range, satKey_length]
  · intro i hi hj
    obtain hi' : i < 57 := by simpa only [Spec.Ed448.bytesAt, List.length_map, List.length_range] using hi
    obtain ha : ((0x3000 : Addr) + BitVec.ofNat 64 i).toNat = 0x3000 + i := by
      change (0x3000 + i % 2 ^ 64) % 2 ^ 64 = 0x3000 + i
      omega_arith
    obtain hne : (0x3000 : Addr) + BitVec.ofNat 64 i ≠ 0x900E := fun h => by
      have := congrArg BitVec.toNat h; rw [ha] at this; simp at this; omega_arith
    simp only [Spec.Ed448.bytesAt, List.getElem_map, List.getElem_range, satMem, hne, ↓reduceIte, ha,
      show ¬ (0x3000 + i < 0x3000 ∨ 0x3039 ≤ 0x3000 + i) from by omega_arith, Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem hj, Option.getD_some]

theorem sat_pk : Spec.Ed448.bytesAt satMem 0x3000 57 = Spec.Ed448.publicKey (Spec.Ed448.bytesAt satMem 0x2000 57) := by
  rw [sat_seed, sat_key]
  rfl

def satState : State where
  gpr r := match r with
    | .r0 => 0x1000 | .r1 => 0x2000 | .r2 => 0x3000 | .r3 => 0x4000 | _ => 0
  sp := 0x9000
  n := false
  z := false
  c := false
  v := false
  mem := satMem
  rd := [⟨0x2000, 57⟩, ⟨0x3000, 57⟩, ⟨0x4000, 0⟩, ⟨0, 0⟩, ⟨0x9000, 16⟩]
  wr := [⟨0x1000, 114⟩, ⟨0x10000, 8192⟩]

theorem sat : ∃ s, (Spec.Ed448.signCachedContract Arm.abi 280).pre s := by
  refine ⟨satState, ?_⟩
  sig_apply_check
  · decide +kernel
  · sig_reduce [Spec.Ed448.signCachedContract, Spec.Ed448.signCachedSig,
      Spec.Ed448.scratchWords, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, satState]
    sig_and_intros
    all_goals try exact sat_pk
    all_goals decide +kernel

theorem sign_implies : signLocal0.Implies (Spec.Ed448.signCachedContract Arm.abi 280) where
  pre := by
    intro s h
    sig_pre [Spec.Ed448.signCachedContract, Spec.Ed448.signCachedSig,
      Spec.Ed448.scratchWords, signLocal0, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
      Arm.State.addr, Arm.stackArg, Arm.stackArgAddr] at h
    sig_split h
    sig_reduce [signLocal0, Arm.State.addr, Arm.stackArg, Arm.stackArgAddr]
    sig_simp [] []
    simp only [BitVec.add_zero, show (280#64) = (280 : Addr) from rfl] at *
    sig_and_intros
    sig_close
    all_goals with_reducible assumption
  post := by
    sig_implies_post [Spec.Ed448.signCachedContract, Spec.Ed448.signCachedSig,
      Spec.Ed448.scratchWords, signLocal0, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
      Arm.State.addr, Arm.stackArg, Arm.stackArgAddr]
  pub := by
    sig_implies_pub [Spec.Ed448.signCachedContract, Spec.Ed448.signCachedSig,
      Spec.Ed448.scratchWords, signLocal0, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
      Arm.State.addr, Arm.stackArg, Arm.stackArgAddr]
  sat := sat

/-- The contract, the comb's table at its static's address. -/
abbrev signSpecC : Contract isa :=
  Spec.Ed448.signCachedContract (Arm.abi.withConsts VG.Impl.Ed448.Arm.combConsts) 280

theorem sign_pre {s : State} (h : signSpecC.pre s) : signLocal.pre s := by
  have hp : (Spec.Ed448.signCachedContract Arm.abi 280).pre (stripConsts VG.Impl.Ed448.Arm.combConsts s) ∧
      ConstsOk VG.Impl.Ed448.Arm.combConsts 280 s := pre_consts.mp h
  obtain ⟨rd, wr, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21,
    c22, c23, c24, c25, c26, c27, c28, c29⟩ := sign_implies.pre _ hp.1
  have hk := hp.2
  have mem : (VG.Impl.Ed448.Arm.combSym, VG.Impl.Ed448.Arm.combWords) ∈ VG.Impl.Ed448.Arm.combConsts :=
    List.mem_singleton_self _
  have fit := hk.fit mem
  rw [combWords_length] at fit
  have ht := hk.2.2.1 _ (by rw [combConsts_regs]; exact List.mem_singleton_self _)
  refine ⟨?_, wr, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21,
    c22, c23, c24, c25, c26, c27, c28, c29, fit, fun j hj => ?_,
    ht.2.1 _ (by rw [show s.wr = _ from wr]; exact List.mem_cons_self),
    ht.2.1 _ (by rw [show s.wr = _ from wr]; exact List.mem_cons_of_mem _ List.mem_cons_self),
    ht.2.2 _ (by simp [Arm.abi, stackBelow])⟩
  · have e1 := hk.1
    rw [combConsts_regs] at e1
    have hl : VG.Impl.Ed448.Arm.combConsts.length = 1 := rfl
    rw [hl] at e1
    change List.take (s.rd.length - VG.Impl.Ed448.Arm.combConsts.length) s.rd = _ at rd
    rw [hl] at rd
    rw [← List.take_append_drop (s.rd.length - 1) s.rd, e1, rd]
    rfl
  · have hw := hk.2.1 _ mem j (by rw [combWords_length]; exact hj)
    dsimp only at hw
    rw [combWords_getD hj] at hw
    exact hw

/-- `satMem` below the table, the table from `0x100000`. -/
def satMemT : Mem := fun a => if a.toNat < 0x100000 then satMem a else combSatMem a

theorem satMemT_frame : Frame [⟨0, 0x100000⟩] combSatMem satMemT := by
  intro x hx
  have hn := hx _ (List.mem_singleton_self _)
  simp only [Region.Contains] at hn
  rw [show (x - 0 : Addr) = x from by simp] at hn
  simp only [satMemT, show ¬ x.toNat < 0x100000 by omega_using [hn], ↓reduceIte]

theorem satMemT_held : ∀ i < 224,
    satMemT.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = VG.Impl.Ed448.Arm.combWords.getD i 0 := by
  intro i hi
  rw [← combSatMem_held i (by rw [combWords_length]; exact hi)]
  refine satMemT_frame.readW (r := ⟨0x100000 + BitVec.ofNat 64 (8 * i), 8⟩) (Region.contains_self _ _)
    ?_ (by decide)
  intro r hr
  rw [List.mem_singleton.mp hr]
  have e : (0x100000 + BitVec.ofNat 64 (8 * i) : Addr).toNat = 0x100000 + 8 * i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    change (0x100000 + 8 * i % 2 ^ 64) % 2 ^ 64 = _
    omega_using [hi]
  refine (Offset.disjoint_of_le (r₁ := ⟨0, 0x100000⟩) ?_ ?_).symm
  · change 0 + 0x100000 ≤ (0x100000 + BitVec.ofNat 64 (8 * i) : Addr).toNat
    omega_using [e]
  · change (0x100000 + BitVec.ofNat 64 (8 * i) : Addr).toNat + 8 ≤ 2 ^ 64
    omega_using [e]

theorem satMemT_low {p : Addr} {n : Nat} (hp : p.toNat + n ≤ 0x100000) :
    Spec.Ed448.bytesAt satMemT p n = Spec.Ed448.bytesAt satMem p n := by
  unfold Spec.Ed448.bytesAt
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.mp hi
  have e : (p + BitVec.ofNat 64 i).toNat = p.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := p.isLt
    omega_using [hp, hi, this]
  simp only [satMemT, e, show p.toNat + i < 0x100000 by omega_using [hp, hi], ↓reduceIte]

theorem satT_pk : Spec.Ed448.bytesAt satMemT 0x3000 57 =
    Spec.Ed448.publicKey (Spec.Ed448.bytesAt satMemT 0x2000 57) := by
  rw [satMemT_low (by decide), satMemT_low (by decide)]
  exact sat_pk

def satStateT : State where
  gpr := satState.gpr
  sp := satState.sp
  n := false
  z := false
  c := false
  v := false
  mem := satMemT
  rd := satState.rd ++ [⟨0x100000, 1792⟩]
  wr := satState.wr
  syms _ := 0x100000

theorem sign_sat : signSpecC.pre satStateT := by
  have held := satMemT_held
  have pk := satT_pk
  generalize eqs : satStateT = s
  sig_pre [Spec.Ed448.signCachedContract, Spec.Ed448.signCachedSig, Spec.Ed448.scratchWords, Arm.abi,
    Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, Arm.State.addr, Arm.stackArg, Arm.stackArgAddr, combConsts_eq,
    Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow]
  subst s
  rw [combWords_length]
  refine ⟨by decide, by decide, by decide, held, by decide, ?_, Region.disjoint_of_sep (by decide), by decide, ?_⟩
  · intro r hr
    change r ∈ [⟨0x1000, 114⟩, ⟨0x10000, 8192⟩] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact Region.disjoint_of_sep (by decide)
  · sig_reduce [satStateT, satState]
    sig_and_intros
    rotate_right 2
    · exact pk
    all_goals first | exact Region.disjoint_of_sep (by decide +kernel) | decide +kernel

theorem sign_implies' : signLocal.Implies signSpecC where
  pre _ h := sign_pre h
  post := by
    sig_implies_post [Spec.Ed448.signCachedContract, Spec.Ed448.signCachedSig,
      Spec.Ed448.scratchWords, signLocal, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
      Arm.State.addr, Arm.stackArg, Arm.stackArgAddr, combConsts_eq, Abi.withConsts]
  pub s₁ s₂ _ _ h := by
    sig_pub [Spec.Ed448.signCachedContract, Spec.Ed448.signCachedSig, Spec.Ed448.scratchWords, Arm.abi,
      Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, Arm.State.addr, Arm.stackArg, Arm.stackArgAddr,
      combConsts_eq, Abi.withConsts] at h
    obtain ⟨hsp, hsy, h0, h1, h2, h3, a0, a1, a2, a3⟩ := h
    exact ⟨hsp, h0, h1, h2, h3, a0, a1, a2, a3, hsy⟩
  sat := ⟨satStateT, sign_sat⟩

theorem sign_implies_fns :
    (signLocalF fv).Implies (Spec.Ed448.signCachedContract
      ((Arm.abi.withConsts VG.Impl.Ed448.Arm.combConsts).withFns [Impl.X448.Arm.mulName fv]) 280) where
  pre := sign_implies'.pre
  post := sign_implies'.post
  pub s t hs ht h := by
    have h' : signSpecC.pub s t ∧
        s.syms (Impl.X448.Arm.mulName fv) = t.syms (Impl.X448.Arm.mulName fv) := by
      simp only [Spec.Ed448.signCachedContract, Sig.contract, Abi.withFns] at h ⊢
      refine ⟨⟨h.1.1, h.2⟩, BitVec.eq_of_toNat_eq ?_⟩
      have e := congrArg BitVec.toNat (h.1.2 _ List.mem_cons_self)
      have a := (s.syms (Impl.X448.Arm.mulName fv)).isLt
      have b := (t.syms (Impl.X448.Arm.mulName fv)).isLt
      simp only [BitVec.toNat_setWidth] at e
      omega
    exact ⟨sign_implies'.pub s t hs ht h'.1, h'.2⟩
  sat := sign_implies'.sat

/-- `vg_ed448_sign_cached` on ARMv7, given the reference comb's agreement
with the specification, whose multiplication's address is public. -/
theorem signCached_verified (hl : BaseCombOk) :
    Verified Arm.target (code fv)
      (Spec.Ed448.signCachedContract
        ((Arm.abi.withConsts VG.Impl.Ed448.Arm.combConsts).withFns [Impl.X448.Arm.mulName fv]) 280) := by
  have hk := sign_implies_fns (fv := fv)
  refine Verified.of_correct ?_ ?_ hk
  · intro s h; exact signCached_ok hl h
  · exact signCached_ct hl

end VG.Proof.Ed448.Arm.SignCached
