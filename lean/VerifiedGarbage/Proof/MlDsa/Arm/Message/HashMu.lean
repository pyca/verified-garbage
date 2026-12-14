module

public import VerifiedGarbage.Proof.MlDsa.Arm.Message.Hash
import VerifiedGarbage.Proof.MlKem.KPke
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Arm.Contract
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.MlKem.Arm.Common
import VerifiedGarbage.Proof.Framework.Arm.CallBody

/-!
# ML-DSA on ARMv7, `sign_message` and `verify_message_cached`: `μ`

Untrusted: everything here is checked by Lean. In `Ctx`, `muHash` leaves
`μ = H(tr ‖ 0 ‖ ctx_len ‖ ctx ‖ M, 64)` at `X + 840` (`muHash_ok`): from the
zeroed state, each absorb continues the message from the position the
previous one returned.
-/

@[expose] public section

namespace VG.Proof.MlDsa.Arm.Message

open VG VG.Arm VG.Impl.MlDsa.Arm.Message
open VG.Proof.MlDsa.Message
open VG.Spec.Sha3 (bytesAt stateAt Repr)
open VG.Spec.MlDsa (Params)

section
variable {L : Lay} {g : Reg → BitVec 32} {m₀ : Mem}

/-- The two bytes `0 ‖ ctx_len` of the formatted message. -/
abbrev hdrBytes (L : Lay) : List Byte := [0, BitVec.ofNat 8 L.ctxLen.toNat]

theorem ofNat_toNat32 (x : BitVec 32) : BitVec.ofNat 32 x.toNat = x := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]

theorem ofNat_toNat_eq32 {x : BitVec 32} {n : Nat} (h : x.toNat = n) : x = BitVec.ofNat 32 n := by
  subst h; exact (ofNat_toNat32 x).symm

/-- The arguments of an absorb are fit, if its data and length are not `r0`. -/
theorem absOk {src len pos : Arg} (h1 : src.ok = true) (h2 : len.ok = true) (h3 : pos.ok = true)
    (r1 : src.isRet = false) (r2 : len.isRet = false) (r3 : len.isR3 = false) :
    argsOk (absArgs src len pos) = true := by
  simp (config := { decide := true }) [argsOk, h1, h2, h3, r1, r2, r3]

theorem padOk {pos : Arg} (h : pos.ok = true) : argsOk (padArgs pos) = true := by
  simp (config := { decide := true }) [argsOk, h]

theorem Ctx.hdrX {t : State} (hc : Ctx L g m₀ t) : bytesAt t.mem (L.X + BitVec.ofNat 64 944) 2 = hdrBytes L :=
  hc.hdr

/-- The regions a call of a sponge function writes lie within `W` or in `STK`. -/
theorem kRegs_w : ∀ r ∈ ([⟨L.ST, 200⟩, ⟨L.KS, 640⟩, L.STK] : List Region), Within r L.W ∨ Region.Sub r L.STK := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  exacts [.inl w_st, .inl w_ks, .inr fun _ h => h]

/-- `muBody`, from the state its call enters it in, with `tr` at `r3`: `μ`,
and the return address back in `lr`. -/
theorem muBody_ok (hL : L.Ok) {t : State} (hc : Ctx L g m₀ t) {trp : BitVec 32} (h3 : t.gpr .r3 = trp)
    (hfit : trp.toNat + 64 ≤ 2 ^ 32) (hin : ∃ R ∈ L.rd ++ L.wr, Within ⟨State.addr trp, 64⟩ R)
    (dS : Region.Disjoint ⟨State.addr trp, 64⟩ ⟨L.ST, 200⟩) (dK : Region.Disjoint ⟨State.addr trp, 64⟩ ⟨L.KS, 640⟩)
    (kD : L.STK.Disjoint ⟨State.addr trp, 64⟩)
    (dR : Region.Disjoint ⟨State.addr trp, 64⟩ ⟨L.X + BitVec.ofNat 64 948, 4⟩) :
    WP isa muBody t fun t' => Ctx L g m₀ t' ∧ t'.gpr .lr = t.gpr .lr ∧
      bytesAt t'.mem L.MU 64 = Spec.MlDsa.H (bytesAt t.mem (State.addr trp) 64 ++ hdrBytes L ++
        bytesAt m₀ (State.addr L.ctx) L.ctxLen.toNat ++ bytesAt m₀ (State.addr L.msg) L.len.toNat) 64 := by
  have hctx := hL.ctxLt
  -- The return address to `X + 948`.
  have hra : State.addr (t.gpr .r7 + BitVec.ofNat 32 oRA) = L.X + BitVec.ofNat 64 948 := by
    rw [hc.r7]; exact hL.xo (by decide)
  unfold muBody
  refine WP.seq (wp_str (by decide) (by rw [hra, hc.wr]; exact hL.inW (by omega_arith)) fun t0 m0 => wp_nil ?_)
  rw [hra] at m0
  have hf0 : Frame [⟨L.X + BitVec.ofNat 64 948, 4⟩] t.mem t0.mem := by
    rw [m0.mem]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  have hc0 : Ctx L g m₀ t0 := hc.keepRA hL m0.rd m0.wr m0.sp (fun r _ _ => by rw [m0.gpr]) hf0
  have ra0 : t0.mem.readW (L.X + BitVec.ofNat 64 948) 32 = t.gpr .lr := by
    rw [m0.mem]; exact Mem.readW_writeW_self32 _ _ _
  have e30 : t0.gpr .r3 = trp := by rw [m0.gpr]; exact h3
  have etr0 : bytesAt t0.mem (State.addr trp) 64 = bytesAt t.mem (State.addr trp) 64 :=
    Proof.MlKem.bytesAt_congr fun i hi =>
      hf0.bytes (R := ⟨State.addr trp, 64⟩) (by simpa using dR) (by show 64 ≤ 2 ^ 64; decide) hi
  -- Zero the state.
  refine WP.seq (WP.mono (zeroSt_ok hL hc0) fun t1 ⟨hc1, hf1, hz, e31⟩ => ?_)
  have ra1 := (Ctx.ra_keep hL hf1 fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact .inl w_st).trans ra0
  have etr : bytesAt t1.mem (State.addr trp) 64 = bytesAt t.mem (State.addr trp) 64 :=
    (Proof.MlKem.bytesAt_congr fun i hi =>
      hf1.bytes (R := ⟨State.addr trp, 64⟩) (by simpa using dS) (by show 64 ≤ 2 ^ 64; decide) hi).trans etr0
  have hR1 : Repr t1.mem L.ST 136 [] := Proof.MlKem.repr_nil hz
  -- `tr`.
  refine WP.seq (WP.mono (kabs_ok hL hc1 (absOk rfl rfl rfl rfl rfl rfl) (show t1.gpr .r3 = trp by rw [e31, e30]) rfl rfl
    (by decide) (by decide) hfit hin dS dK kD) fun t2 ⟨hc2, hf2, hR2, _⟩ => ?_)
  have ra2 := (Ctx.ra_keep hL hf2 kRegs_w).trans ra1
  have hR2 := hR2 [] hR1 rfl
  rw [List.nil_append, etr] at hR2
  -- `0 ‖ ctx_len`.
  have fS : Region.Disjoint ⟨L.X + BitVec.ofNat 64 944, 2⟩ ⟨L.ST, 200⟩ := by
    have := Offset.disjoint L.X (d := 944) (n := 2) (e := 0) (k := 200) (by omega_arith) (by omega_arith) (by omega_arith)
    simpa only [x0] using this
  have fK : Region.Disjoint ⟨L.X + BitVec.ofNat 64 944, 2⟩ ⟨L.KS, 640⟩ :=
    Offset.disjoint L.X (d := 944) (n := 2) (e := 200) (k := 640) (by omega_arith) (by omega_arith) (by omega_arith)
  have ehd : State.addr (L.X32 + BitVec.ofNat 32 944) = L.X + BitVec.ofNat 64 944 := hL.xo (by decide)
  refine WP.seq (WP.mono (kabs_ok hL hc2 (dp := L.X32 + BitVec.ofNat 32 944) (absOk rfl rfl rfl rfl rfl rfl)
    (by rw [hc2.off]; rfl) rfl rfl (by decide) (by decide) (by rw [x32_toNat hL (by decide)]; have := hL.x32_lt; omega_arith)
    (by rw [ehd]; exact cov_x hL (e := 944) (k := 2) (by omega_arith)) (by rw [ehd]; exact fS) (by rw [ehd]; exact fK)
    (by rw [ehd]; exact hL.stk_x (by omega_arith)))
    fun t3 ⟨hc3, hf3, hR3, _⟩ => ?_)
  have ra3 := (Ctx.ra_keep hL hf3 kRegs_w).trans ra2
  have hR3 := hR3 _ hR2 (by rw [Proof.MlKem.bytesAt_length])
  rw [ehd, hc2.hdrX] at hR3
  -- The context string.
  have hcl : (Arg.slot fCtxLen).val t3 = BitVec.ofNat 32 L.ctxLen.toNat := by
    rw [hc3.slotV hL (f := fCtxLen) (j := 4) rfl (by omega_arith), ofNat_toNat32]; rfl
  refine WP.seq (WP.mono (kabs_ok hL hc3 (absOk rfl rfl rfl rfl rfl rfl)
    (by rw [hc3.slotV hL (f := fCtx) (j := 3) rfl (by omega_arith)]; rfl) hcl rfl (by decide) (by omega_arith) hL.nCtx
    ⟨L.CTX, List.mem_append_left _ hL.inCtx, within_self _⟩
    (by have := hL.x_r hL.xCtx (e := 0) (k := 200) (by omega_arith); simpa only [x0] using this.symm)
    (hL.x_r hL.xCtx (e := 200) (k := 640) (by omega_arith)).symm hL.kCtx)
    fun t4 ⟨hc4, hf4, hR4, hx4⟩ => ?_)
  have ra4 := (Ctx.ra_keep hL hf4 kRegs_w).trans ra3
  have hR4 := hR4 _ hR3 (by simp only [List.length_append, Proof.MlKem.bytesAt_length, List.length_cons, List.length_nil])
  rw [hc3.bytesAt_eq hL.xCtx hL.kCtx (by have := hL.nCtx; omega_arith)] at hR4
  -- The message.
  have hln : (Arg.slot fLen).val t4 = BitVec.ofNat 32 L.len.toNat := by
    rw [hc4.slotV hL (f := fLen) (j := 2) rfl (by omega_arith), ofNat_toNat32]; rfl
  refine WP.seq (WP.mono (kabs_ok hL hc4 (absOk rfl rfl rfl rfl rfl rfl)
    (by rw [hc4.slotV hL (f := fMsg) (j := 1) rfl (by omega_arith)]; rfl) hln (ofNat_toNat_eq32 hx4)
    (Nat.mod_lt _ (by decide)) L.len.isLt hL.nMsg ⟨L.MSG, List.mem_append_left _ hL.inMsg, within_self _⟩
    (by have := hL.x_r hL.xMsg (e := 0) (k := 200) (by omega_arith); simpa only [x0] using this.symm)
    (hL.x_r hL.xMsg (e := 200) (k := 640) (by omega_arith)).symm hL.kMsg)
    fun t5 ⟨hc5, hf5, hR5, hx5⟩ => ?_)
  have ra5 := (Ctx.ra_keep hL hf5 kRegs_w).trans ra4
  have hR5 := hR5 _ hR4 (by simp only [List.length_append, Proof.MlKem.bytesAt_length, List.length_cons, List.length_nil])
  rw [hc4.bytesAt_eq hL.xMsg hL.kMsg (by have := hL.nMsg; omega_arith)] at hR5
  -- Pad and squeeze.
  refine WP.seq (WP.mono (kpad_ok hL hc5 (padOk rfl) (ofNat_toNat_eq32 hx5) (Nat.mod_lt _ (by decide)))
    fun t6 ⟨hc6, hf6, hS6⟩ => ?_)
  have ra6 := (Ctx.ra_keep hL hf6 kRegs_w).trans ra5
  have hS6 := hS6 _ hR5 (by simp only [List.length_append, Proof.MlKem.bytesAt_length, List.length_cons, List.length_nil]; omega_arith)
  refine WP.seq (WP.mono (ksqz_ok hL hc6) fun t7 ⟨hc7, hf7, hm7⟩ => ?_)
  have ra7 := (Ctx.ra_keep hL hf7 fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    exacts [.inl w_st, .inl w_mu, .inl w_ks, .inr fun _ h => h]).trans ra6
  -- The return address back to `lr`.
  refine wp_ldr (by decide) (by rw [hc7.r7, hL.xo (o := oRA) (by decide)]; exact hc7.inX hL (by decide)) fun t8 o8 e8 => wp_nil ?_
  have hm8 : bytesAt t8.mem L.MU 64 = bytesAt t7.mem L.MU 64 := by rw [o8.mem]
  refine ⟨hc7.regs o8.rd o8.wr o8.sp o8.mem fun r hr hl => o8.gpr r (by simpa using hl), ?_, ?_⟩
  · rw [e8, hc7.r7, hL.xo (o := oRA) (by decide)]; exact ra7
  rw [hm8, hm7, hS6, Spec.MlDsa.H, Proof.MlKem.shake256_eq]

/-- `muHash`: `tr` to `r3`, and the call of `muBody`. -/
theorem muHash_ok (hL : L.Ok) {t : State} (hc : Ctx L g m₀ t)
    {tr : Arg} (hok : tr.ok = true) {trp : BitVec 32}
    (htr : ∀ t', Ctx L g m₀ t' → tr.val t' = trp) (hfit : trp.toNat + 64 ≤ 2 ^ 32)
    (hin : ∃ R ∈ L.rd ++ L.wr, Within ⟨State.addr trp, 64⟩ R)
    (dS : Region.Disjoint ⟨State.addr trp, 64⟩ ⟨L.ST, 200⟩) (dK : Region.Disjoint ⟨State.addr trp, 64⟩ ⟨L.KS, 640⟩)
    (kD : L.STK.Disjoint ⟨State.addr trp, 64⟩)
    (dR : Region.Disjoint ⟨State.addr trp, 64⟩ ⟨L.X + BitVec.ofNat 64 948, 4⟩) :
    WP isa (muHash tr) t fun t' => Ctx L g m₀ t' ∧
      bytesAt t'.mem L.MU 64 = Spec.MlDsa.H (bytesAt t.mem (State.addr trp) 64 ++ hdrBytes L ++
        bytesAt m₀ (State.addr L.ctx) L.ctxLen.toNat ++ bytesAt m₀ (State.addr L.msg) L.len.toNat) 64 := by
  refine WP.seq (WP.mono (Arg.mov_ok .r3 (by decide) tr hok t (hc.xOk hL)) fun t1 ⟨e1, o1⟩ => ?_)
  have hc1 : Ctx L g m₀ t1 := hc.regs o1.rd o1.wr o1.sp o1.mem fun r hr hl => o1.gpr r (not_pres hr hl _)
  have hcE : Ctx L g m₀ t1.callEntry := hc1.regs rfl rfl rfl rfl fun r hr hl =>
    State.callEntry_gpr t1 (not_pres hr hl _ (by decide))
  refine WP.callBody (WP.mono (muBody_ok hL hcE (trp := trp)
    (by rw [State.callEntry_gpr t1 (by decide), e1, htr t hc]) hfit hin dS dK kD dR) fun u ⟨hu, lr, hμ⟩ => ⟨lr, hu, ?_⟩)
  rw [hμ, State.callEntry_mem, o1.mem]

/-! ## `tr = H(pk, 64)` -/

end

end VG.Proof.MlDsa.Arm.Message
