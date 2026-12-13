module

public import VerifiedGarbage.Proof.AesGcm.AArch64.Crypt
public import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.Tbl
public import VerifiedGarbage.Proof.Framework.AArch64.Call
public import VerifiedGarbage.Proof.Gcm.AArch64.Stitch.Steps
import VerifiedGarbage.Proof.Aes.AArch64.Aese.Ctr32
import VerifiedGarbage.Proof.Aes.AArch64.CodeLit
import VerifiedGarbage.Proof.AesGcm.AArch64.Front
import VerifiedGarbage.Proof.AesGcm.AArch64.Loops
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Gcm.AArch64.Stitch.Ok
import VerifiedGarbage.Proof.Gcm.AArch64.Stitch.SealBuffers
import VerifiedGarbage.Proof.Gcm.Spec
import VerifiedGarbage.Proof.Gcm.StreamTo


/-!
# Interleaved counter mode and GHASH on AArch64: `dec`

Untrusted: everything here is checked by Lean. `finish_ok`: `Y` and the
counter stored back; `decM_ok`: `Impl.Gcm.AArch64.Stitch.dec to` meets `DPostT` from a state of
`KPreM`, for any `ghPart` that is GHASH (`Gh8Ok`), the plaintext over the text or, out of place, at the destination.
-/

@[expose] public section

namespace VG.Proof.Gcm.AArch64.Stitch

open VG VG.AArch64
open VG.AArch64.RegUpd (v_setV_self v_setV_of_ne gpr_setV mem_setV rd_setV wr_setV sp_setV v_write
  gpr_write gpr_write_self gpr_write_of_ne mem_write rd_write wr_write sp_write)
open VG.Proof.Aes.AArch64 (DataInv DataInvM dataInvM_self dataInvM_frame dataInvM_store1 ctr32_of_dataInvM keyStream)
open VG.Proof.Aes.AArch64.Aese (sw32)
open VG.Proof.Gcm.AArch64.Pmull (ext8 VOnly blockAt_store ext8_ext8)
open VG.Spec.Gcm (Block blockAt blocksAt inc32 aesWith ghashFrom ctr32)
open VG.Impl.Gcm.AArch64.Stitch

/-- What `finish` leaves. -/
structure FPost (s₀ : State) (to : Bool) (hb : Nat → Block) (s : State) : Prop where
  y : blockAt s.mem (stp s₀ + BitVec.ofNat 64 16) = yh s₀ hb (8 * nb s₀)
  ctr : blockAt s.mem (stp s₀ + BitVec.ofNat 64 48) = Nat.repeat inc32 (8 * nb s₀) (icb s₀)
  data : DataInvM s₀.mem s.mem (dp s₀) (op s₀ to) (8 * nb s₀) (8 * nb s₀) (kst s₀)
  frame : Frame [yR s₀, cR s₀, oR s₀ to] s₀.mem s.mem
  gpr : ∀ r, r ∉ kRegsT to → s.gpr r = s₀.gpr r
  sp : s.sp = s₀.sp
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr

theorem finish_ok {s₀ : State} {to : Bool} (hp : KPreM s₀ to) {hb : Nat → Block} {s : State}
    (hI : LInv s₀ to hb (nb s₀) (nb s₀) s) : WP isa (.block finish) s (FPost s₀ to hb) := by
  have hn := hp.n16
  have hs := hp.wrap_s
  have g20 : s.gpr .x20 = stp s₀ := hI.gpr _ (notMem_kRegsT _ (by decide))
  have e60 : stp s₀ + BitVec.ofNat 64 60 = stp s₀ + BitVec.ofNat 64 48 + BitVec.ofNat 64 12 := by
    rw [Offset.add_add]
  have hy : InRegions s.wr (s.gpr .x20 + BitVec.ofNat 64 16) 16 := by rw [hI.wr, g20]; exact hp.y_in
  have hc : InRegions s.wr (s.gpr .x20 + BitVec.ofNat 64 60) 4 := by
    rw [hI.wr, g20, e60]
    exact CallLay.inRegions_sub hp.c_in (by omega_using []) (by omega_using [])
  rw [finish, WP.block_cons_iff]
  refine ⟨_, Pmull.exec_rev64b Y Y _, ?_⟩
  rw [WP.block_cons_iff]
  refine ⟨_, Pmull.exec_strq (t := Y) (off := 16) (by decide) (by decide)
    (by simpa only [wr_setV, gpr_setV] using hy), ?_⟩
  rw [WP.block_cons_iff]
  refine ⟨_, exec_rev32, ?_⟩
  rw [WP.block_cons_iff]
  refine ⟨_, exec_str_w (off := 60) (by decide) (by
    simpa only [wr_write, gpr_write_of_ne _ _ _ (show Reg.x20 ≠ Reg.x12 by decide), wr_setV, gpr_setV] using hc),
    WP.block_nil ?_⟩
  simp only [gpr_write_of_ne _ _ _ (show Reg.x20 ≠ Reg.x12 by decide), gpr_setV, gpr_write_self, g20,
    v_setV_self, mem_setV, mem_write, State.read, sw32, e60]
  have hx10 : BitVec.setWidth Size.w.bits (s.gpr .x10) = ctr0 s₀ + BitVec.ofNat 32 (8 * nb s₀) := by
    have := hI.x10; simp only [State.read] at this; exact this
  rw [hx10]
  generalize hm₁ : s.mem.write (stp s₀ + BitVec.ofNat 64 16) 16 (VRevOp.eval .rev64b (s.v Y)) = m₁
  -- `Y`.
  have fy : Frame [yR s₀] s.mem m₁ := by
    rw [← hm₁]; exact (Frame.refl _ _).write (List.mem_singleton_self _) _ (Region.contains_self _ _)
  have hy₁ : blockAt m₁ (stp s₀ + BitVec.ofNat 64 16) = yh s₀ hb (8 * nb s₀) := by
    rw [← hm₁, blockAt_store, hI.y, ext8_ext8]
  -- The counter block, apart from `Y` and the data.
  have hcb : ∀ k < 16, m₁ (stp s₀ + BitVec.ofNat 64 48 + BitVec.ofNat 64 k) =
      s₀.mem (stp s₀ + BitVec.ofNat 64 48 + BitVec.ofNat 64 k) := fun k hk => by
    rw [fy.bytes (R := cR s₀) (by simp only [List.mem_singleton, forall_eq]; exact hp.y_c.symm)
      (by show (16 : Nat) ≤ 2 ^ 64; decide) hk]
    exact hI.frame.bytes (R := cR s₀) (by simp only [List.mem_singleton, forall_eq]; exact hp.o_c.symm)
      (by show (16 : Nat) ≤ 2 ^ 64; decide) hk
  have hcb₁ : blockAt m₁ (stp s₀ + BitVec.ofNat 64 48) = icb s₀ :=
    Proof.Gcm.blockAt_congr fun k hk => hcb k hk
  have hlo : rev32 (m₁.readW (stp s₀ + BitVec.ofNat 64 48 + BitVec.ofNat 64 12) 32) = ctr0 s₀ := by
    rw [Proof.Aes.AArch64.icb_lo, hcb₁]
  refine ⟨?_, ?_, ?_, ?_, fun r hr => ?_, hI.sp, hI.rd, hI.wr⟩
  · -- `Y`, apart from the counter word.
    dsimp only
    rw [← hy₁]
    refine Proof.Gcm.blockAt_congr fun k hk => ?_
    exact ((Frame.refl [⟨stp s₀ + BitVec.ofNat 64 48 + BitVec.ofNat 64 12, 4⟩] m₁).writeW
      (List.mem_singleton_self _) _ (Region.contains_self _ _)).bytes (R := yR s₀)
      (by simp only [List.mem_singleton, forall_eq]
          exact hp.y_c.sub_right (Offset.sub_base _ (by omega_using [])))
      (by show (16 : Nat) ≤ 2 ^ 64; decide) hk
  · -- The counter.
    dsimp only
    rw [← hcb₁]
    refine Proof.Aes.AArch64.ctr_after fun k hk => ?_
    rw [Proof.Aes.AArch64.writeW_apply, Proof.Aes.AArch64.off_toNat _ (by omega_using [hk]) (by omega_using []), hlo]
    by_cases h : 12 ≤ k
    · rw [ite_eq_left h, ite_eq_left (show k - 12 < 32 / 8 by omega_using [hk]), ite_eq_right (show ¬ k < 12 by omega_using [h]),
        BitVec.setWidth_eq]
      congr 3
      apply BitVec.eq_of_toNat_eq; simp
    · rw [ite_eq_right h, ite_eq_right (show ¬ 2 ^ 64 + k - 12 < 32 / 8 by omega_using []),
        ite_eq_left (show k < 12 by omega_using [h])]
  · -- The data.
    dsimp only
    refine dataInvM_frame (rs := [yR s₀, cR s₀]) ?_ ?_ (by omega_using [hn])
      (by have := hI.data; rw [show 8 * nb s₀ = 8 * nb s₀ from rfl] at this; exact this)
    · rw [← hm₁]
      exact (((Frame.refl _ _).write (List.mem_cons_self ..) _ (Region.contains_self _ _)).writeW
        (List.mem_cons_of_mem _ (List.mem_singleton_self _)) _
        (Offset.contains_base _ (by omega_using []) (by omega_using [])))
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (show (⟨op s₀ to, 16 * (8 * nb s₀)⟩ : Region) = oR s₀ to by simp [oR]; omega_using []) ▸ hp.o_y
      · exact (show (⟨op s₀ to, 16 * (8 * nb s₀)⟩ : Region) = oR s₀ to by simp [oR]; omega_using []) ▸ hp.o_c
  · -- The frame.
    dsimp only
    rw [← hm₁]
    exact ((hI.frame.mono fun r hr => by simp at hr ⊢; exact .inr (.inr hr)).write (List.mem_cons_self ..) _
      (Region.contains_self _ _)).writeW (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _
      (Offset.contains_base _ (by omega_using []) (by omega_using []))
  · have hk := (kRegsT_not hr).1
    simp only [kRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    dsimp only
    rw [gpr_write_of_ne _ _ _ hk.2.2.2.1, hI.gpr r hr]

/-! ## The loops -/

/-- The decryption to `x15`: over the text, or out of place. -/
theorem openBuffers_ok {s₀ : State} (hp : KPreM s₀ true) (gh : Gh8Ok) :
    WP isa openBuffers s₀ (DPostT s₀ true) := by
  unfold openBuffers
  refine WP.seq (WP.mono (setup_ok hp (blockO s₀)) fun s₁ hI₁ => ?_)
  refine WP.seq (WP.mono (byRounds_ok hp (f := decLoop) hI₁ fun s hI => decLoop_ok hp gh hI)
    fun s₂ hI₂ => ?_)
  refine WP.mono (finish_ok hp hI₂) fun s' h => ⟨ctr32_of_dataInvM h.data, h.ctr, ?_, h.frame,
    h.gpr, h.sp, h.rd, h.wr⟩
  rw [h.y]
  rfl

/-- Calling the shared kernel preserves the link register for the architectural return. -/
theorem openCall_ok {s : State} (hp : KPreM s true) (gh : Gh8Ok) :
    WP isa openCall s (fun u => DPostT s true u (kRegsT true ++ linkRegs)) := by
  have hp' : KPreM s.callEntry true := ⟨hp.rounds, hp.nb1, hp.k_in, hp.y_in, hp.c_in, hp.d_in, hp.o_in,
    hp.t_in, hp.o_k, hp.o_y, hp.o_c, hp.o_t, hp.d_o, hp.y_c, hp.wrap_d, hp.wrap_o, hp.wrap_k, hp.wrap_t, hp.wrap_s,
    hp.tbl⟩
  obtain ⟨tr, u, run, h⟩ := openBuffers_ok hp' gh
  refine ⟨_, _, Exec.call (call_callEntry s) run ?_, h.data, h.ctr, h.y, h.frame, ?_, h.sp, h.rd, h.wr⟩
  · simp only [isa, ret, h.gpr .x30 (by decide), ite_true]
  · intro r hr
    simp only [List.mem_append, not_or] at hr
    exact (h.gpr r hr.1).trans (s.callEntry_gpr hr.2)

/-- The decryption to `op s₀ to`: over the text, whose address it passes as
the destination, or out of place. -/
theorem decM_ok {s₀ : State} {to : Bool} (hp : KPreM s₀ to) (gh : Gh8Ok) :
    WP isa (dec to) s₀ (fun u => DPostT s₀ to u (kRegsT true ++ linkRegs)) := by
  cases to with
  | true => exact openCall_ok hp gh
  | false =>
    let u := s₀.write .x .x15 (dp s₀)
    have ru : runBlock isa [.addImm .x .x15 .x23 0] s₀ = some u := by
      rw [runBlock_cons, exec_addImm_x (by decide), runStep_some, runBlock_nil]
      simp [u, dp, State.read, Size.bits]
    have pu : KPreM u true := ⟨hp.rounds, hp.nb1, hp.k_in, hp.y_in, hp.c_in, hp.d_in, hp.o_in,
      hp.t_in, hp.o_k, hp.o_y, hp.o_c, hp.o_t, fun _ => .inl rfl, hp.y_c, hp.wrap_d, hp.wrap_o, hp.wrap_k, hp.wrap_t,
      hp.wrap_s, hp.tbl⟩
    refine WP.seq (WP.of_runBlock ⟨u, ru, WP.mono (openCall_ok pu gh) fun t z => ?_⟩)
    refine ⟨z.data, z.ctr, z.y, z.frame, ?_, z.sp, z.rd, z.wr⟩
    intro r h
    exact (z.gpr r h).trans (gpr_write_of_ne _ _ _ fun e => h (e ▸ List.mem_cons_self))

end VG.Proof.Gcm.AArch64.Stitch

end

/-!
# AES-GCM on AArch64, interleaved: the first bytes

Untrusted: everything here is checked by Lean. After `front`, from a state of
`SIn`: `stitched [] tb enc` (`Impl.AesGcm.AArch64.Stitch`) encrypts the first
`pre n = 128 ⌊n / 128⌋` bytes of the text and continues `Y` over their
ciphertext, as `vg_aes_ctr32` and `vg_ghash` would, for any `tb` that writes
the table of keys (`TbOk`) and any `ghPart` that is GHASH (`Gh8Ok`):
`stitchE_ok`; `stitched [] tb dec` decrypts them and continues `Y` over them
as they were: `stitchD_ok`. Both leave `SMid`.
-/

@[expose] public section

namespace VG.Proof.AesGcm.AArch64.Stitch

open VG VG.AArch64
open VG.AArch64.RegUpd (gpr_write gpr_write_self gpr_write_of_ne mem_write rd_write wr_write sp_write)
open VG.Proof.AesGcm.AArch64
open VG.Proof.Gcm (Ctr xorKs)
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (Block blockAt blocksAt ghash blocks)
open VG.Proof.Gcm (blocks_append)
open VG.Proof.Gcm.AArch64.Stitch (KPre KPreM EPost TblOk Gh8Ok)

/-- The bytes the interleaved loop takes. -/
abbrev pre (n : Nat) : Nat := 128 * (n / 128)

/-- What the interleaved loop writes: `Y`, the counter block, the bytes it
takes and the table of keys. -/
abbrev sFrame (St W D : Addr) (n : Nat) : List Region :=
  [⟨St + BitVec.ofNat 64 16, 16⟩, ⟨St + BitVec.ofNat 64 48, 16⟩, ⟨D, pre n⟩, tblR W]

/-- `tb` writes the table of keys of `H`, from a state with the registers,
memory and regions of `s`. -/
def TbOk (Wn : Nat) (Ctx St W SP : Addr) (H : Block) (tb : List Instr) (s : State) : Prop :=
  ∀ u : State, Env Wn Ctx St W SP u → u.mem = s.mem → u.rd = s.rd → u.wr = s.wr →
    (∀ r, r ≠ .x9 → u.gpr r = s.gpr r) →
    WP isa (.block tb) u fun t => TblOk t.mem W H ∧ Frame [tblR W] u.mem t.mem ∧
      (∀ r, r ≠ .x5 → t.gpr r = u.gpr r) ∧ t.sp = u.sp ∧ t.rd = u.rd ∧ t.wr = u.wr

/-- `SIn` for the decryption from the `n` bytes at `D` to `O`: over them
(`to` false, `O = D`), or out of place (`to`), to `O` in `x15`, apart from
them. -/
structure SInM (Wn : Nat) (Ctx St W SP : Addr) (H : Block) (x : List Byte) (icb : Block) (R : Nat) (D O : Addr)
    (n : Nat) (to : Bool) (s : State) : Prop where
  env : Env Wn Ctx St W SP s
  x22 : s.gpr .x22 = BitVec.ofNat 64 R
  rounds : R = 10 ∨ R = 12 ∨ R = 14
  x23 : s.gpr .x23 = D
  x26 : s.gpr .x26 = BitVec.ofNat 64 n
  src : DataOk Wn St W s D n
  out : DataW Wn Ctx St W s O n
  mode : cond to (s.gpr .x15 = O ∧ (⟨D, n⟩ : Region).Disjoint ⟨O, n⟩) (O = D)
  hH : blockAt s.mem (Ctx + BitVec.ofNat 64 240) = H
  cb : blockAt s.mem (St + BitVec.ofNat 64 48) = icb
  y : blockAt s.mem (St + BitVec.ofNat 64 16) = ghash H (blocks x)
  xm : x.length % 16 = 0

/-- After the interleaved loop, from `s`: the first `pre n` bytes at `D`
encrypted (or decrypted) to `O`, the counter past them, and `Y` continued
over `c`. -/
structure SMid (Wn : Nat) (Ctx St W SP : Addr) (H : Block) (x : List Byte) (icb : Block) (R : Nat) (D O : Addr)
    (n : Nat) (c : Mem → List Byte) (s t : State) : Prop where
  env : Env Wn Ctx St W SP t
  gpr : ∀ r, r ∉ [Reg.x5, .x9, .x10, .x11, .x12, .x13, .x14, .x15] → (hl : r ∉ linkRegs := by decide) → t.gpr r = s.gpr r
  data : bytesAt t.mem O (pre n) = xorKs (ciphOf s.mem Ctx R) icb 0 (bytesAt s.mem D (pre n))
  ctr : Ctr t.mem (St + BitVec.ofNat 64 48) (St + BitVec.ofNat 64 64) (ciphOf s.mem Ctx R) icb (pre n)
  y : blockAt t.mem (St + BitVec.ofNat 64 16) = ghash H (blocks (x ++ c t.mem))
  frame : Frame (sFrame St W O n) s.mem t.mem
  sp : t.sp = s.sp
  rd : t.rd = s.rd
  wr : t.wr = s.wr

theorem notMem_k15 {r : Reg} (h : r ∉ [Reg.x5, .x9, .x10, .x11, .x12, .x13, .x14, .x15]) :
    r ∉ Reg.x15 :: Gcm.AArch64.Stitch.kRegs := by
  simp only [Gcm.AArch64.Stitch.kRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at h ⊢
  exact ⟨h.2.2.2.2.2.2.2, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

section
variable {Wn : Nat} {Ctx St W SP : Addr} (L : Lay Wn Ctx St W)
include L

/-- The loops' precondition, from the environment and the table. -/
theorem kpre_of {t : State} {R : Nat} {D O : Addr} {n : Nat} {to : Bool} (he : Env Wn Ctx St W SP t)
    (h22 : t.gpr .x22 = BitVec.ofNat 64 R) (hR : R = 10 ∨ R = 12 ∨ R = 14) (h23 : t.gpr .x23 = D)
    (h26 : t.gpr .x26 = BitVec.ofNat 64 n) (hd : DataOk Wn St W t D n)
    (ho : DataW Wn Ctx St W t O n) (hm : cond to (t.gpr .x15 = O ∧ (⟨D, n⟩ : Region).Disjoint ⟨O, n⟩) (O = D))
    (h1 : 128 ≤ n) (tok : TblOk t.mem W (blockAt t.mem (Ctx + BitVec.ofNat 64 240))) (hWn : 768 ≤ Wn ∧ Wn ≤ 2560 := by first | with_reducible assumption | decide) : KPreM t to := by
  obtain hWn := he.perm.hWn
  have hn := hd.lt
  have hnb : Gcm.AArch64.Stitch.nb t = n / 128 := by
    simp only [Gcm.AArch64.Stitch.nb, h26, toNat_ofNat_of_lt hn]
  have hp : 128 * (n / 128) ≤ n := Nat.mul_div_le n 128
  have hop : Gcm.AArch64.Stitch.op t to = O := by
    cases to with
    | false => exact h23.trans hm.symm
    | true => exact hm.1
  obtain ⟨e19, e20, e21, -, perm⟩ := he
  subst e19 e20 e21 h23
  have hR' : Gcm.AArch64.Stitch.rounds t = R := by
    simp only [Gcm.AArch64.Stitch.rounds, h22, toNat_ofNat_of_lt (show R < 2 ^ 64 by omega_arith)]
  exact {
    rounds := hR' ▸ hR
    nb1 := by rw [hnb]; omega_arith
    k_in := perm.ctx _ _ ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩
    y_in := perm.stW (d := 16) (n := 16) (by decide)
    c_in := perm.stW (d := 48) (n := 16) (by decide)
    d_in := by rw [hnb]; exact covers_prefix hd.rd hp _ _ ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩
    o_in := by
      rw [hnb, hop]; exact covers_prefix ho.wr hp _ _ ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩
    t_in := perm.wRn (d := 512) (n := 192) (by omega)
    o_k := by
      simp only [Gcm.AArch64.Stitch.oR, Gcm.AArch64.Stitch.kR, hnb, hop]
      exact ho.ctx.symm.sub_left (Region.sub_prefix hp)
    o_y := by
      simp only [Gcm.AArch64.Stitch.oR, Gcm.AArch64.Stitch.yR, hnb, hop]
      exact (ho.ok.st.sub_left (Region.sub_prefix hp)).sub_right (Lay.stSub (by decide))
    o_c := by
      simp only [Gcm.AArch64.Stitch.oR, Gcm.AArch64.Stitch.cR, hnb, hop]
      exact (ho.ok.st.sub_left (Region.sub_prefix hp)).sub_right (Lay.stSub (by decide))
    o_t := by
      simp only [Gcm.AArch64.Stitch.oR, Gcm.AArch64.Stitch.tR, hnb, hop]
      exact (ho.ok.w.sub_left (Region.sub_prefix hp)).sub_right (Lay.wSub (by omega))
    d_o := fun h => by
      subst h
      obtain ⟨-, hdo⟩ := hm
      simp only [Gcm.AArch64.Stitch.dR, Gcm.AArch64.Stitch.oR, hnb, hop]
      exact .inr ((hdo.sub_left (Region.sub_prefix hp)).sub_right (Region.sub_prefix hp))
    y_c := Offset.disjoint _ (.inl (by decide)) (by decide) (by decide)
    wrap_d := by rw [hnb]; change (t.gpr .x23).toNat + 128 * (n / 128) ≤ 2 ^ 64; have := hd.wrap; omega_arith
    wrap_o := by rw [hnb, hop]; have := ho.ok.wrap; omega_arith
    wrap_k := L.cw
    wrap_t := by change (t.gpr .x19).toNat + 704 ≤ 2 ^ 64; have := L.ww; omega_arith
    wrap_s := by change (t.gpr .x20).toNat + 64 ≤ 2 ^ 64; have := L.sw; omega_arith
    tbl := tok }

/-- The table is apart from the context, the state and the data. -/
theorem tbl_ctx : ∀ r ∈ [tblR W], (⟨Ctx, 256⟩ : Region).Disjoint r := by
  intro r hr; simp only [List.mem_singleton] at hr; subst hr
  exact L.cw'.sub_right (Lay.wSub (by have := L.hWn; omega))

theorem tbl_st {d k : Nat} (h : d + k ≤ 80) : ∀ r ∈ [tblR W], (⟨St + BitVec.ofNat 64 d, k⟩ : Region).Disjoint r := by
  intro r hr; simp only [List.mem_singleton] at hr; subst hr
  exact (L.sb.sub_left (Lay.stSub h)).sub_right (Offset.sub W (by decide) (by have := L.hWn; omega))

/-- The interleaved loop `k`, the table written first if there are any
batches of eight blocks, given what `k` leaves from a state of `KPreM`. -/
theorem stitch_core {H : Block} {x : List Byte} {icb : Block} {R : Nat} {D O : Addr} {n : Nat} {to : Bool}
    {s : State} {tb : List Instr} (htb : TbOk Wn Ctx St W SP H tb s) (hs : SInM Wn Ctx St W SP H x icb R D O n to s)
    {k : Prog isa} {c : Mem → List Byte} (h0 : n / 128 = 0 → ∀ m, c m = [])
    (hk : ∀ t, KPreM t to → Env Wn Ctx St W SP t → Frame [tblR W] s.mem t.mem →
      (∀ r, r ≠ .x5 → r ≠ .x9 → t.gpr r = s.gpr r) → t.sp = s.sp → t.rd = s.rd → t.wr = s.wr →
      WP isa k t (SMid Wn Ctx St W SP H x icb R D O n c s)) (hWn : 768 ≤ Wn ∧ Wn ≤ 2560 := by first | with_reducible assumption | decide) :
    WP isa (Impl.AesGcm.AArch64.Stitch.stitched [] tb k) s (SMid Wn Ctx St W SP H x icb R D O n c s) := by
  have hn := hs.src.lt
  rw [Impl.AesGcm.AArch64.Stitch.stitched, WP.seq_iff, WP.block_cons_iff]
  refine ⟨_, exec_lsr_x (sh := 7) (by decide), WP.block_nil ?_⟩
  generalize hs₁ : s.write .x .x9 (s.read .x .x26 >>> 7) = s₁
  have e9 : s₁.gpr .x9 = BitVec.ofNat 64 (n / 128) := by
    rw [← hs₁, gpr_write_self]
    simp only [State.read, BitVec.setWidth_eq, Size.bits, hs.x26]
    exact Gcm.AArch64.Stitch.ushr7 hn
  have g₁ : ∀ r, r ≠ .x9 → s₁.gpr r = s.gpr r := fun r h => by rw [← hs₁, gpr_write_of_ne _ _ _ h]
  have m₁ : s₁.mem = s.mem := by rw [← hs₁, mem_write]
  have sp₁ : s₁.sp = s.sp := by rw [← hs₁, sp_write]
  have rd₁ : s₁.rd = s.rd := by rw [← hs₁, rd_write]
  have wr₁ : s₁.wr = s.wr := by rw [← hs₁, wr_write]
  have he₁ : Env Wn Ctx St W SP s₁ := hs.env.keep (fun r hr => g₁ r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide)) sp₁ rd₁ wr₁
  refine WP.ite _ (Proof.Aes.AArch64.Aese.eval_zero e9 (by omega_arith)) (fun h => ?_) (fun h => ?_)
  · have hz : n / 128 = 0 := by simpa using h
    have hp : pre n = 0 := by simp only [pre, hz]
    refine WP.block_nil ⟨he₁, fun r hr _ => g₁ r (by simp at hr; exact hr.2.1), ?_, ?_, ?_, ?_, sp₁, rd₁, wr₁⟩
    · rw [hp]; rfl
    · rw [hp, m₁]; exact Proof.Gcm.ctr_zero _ _ _ _ hs.cb
    · rw [h0 hz, List.append_nil, m₁]; exact hs.y
    · rw [m₁]; exact Frame.refl _ _
  · have h1 : 128 ≤ n := by
      have : ¬ n / 128 = 0 := by simpa using h
      omega_arith
    rw [List.nil_append, WP.seq_iff]
    refine WP.mono (htb s₁ he₁ m₁ rd₁ wr₁ g₁) fun t ⟨tok, ft, gt, spt, rdt, wrt⟩ => ?_
    rw [m₁] at ft
    have gts : ∀ r, r ≠ .x5 → r ≠ .x9 → t.gpr r = s.gpr r := fun r h5 h9 => by rw [gt r h5, g₁ r h9]
    have het : Env Wn Ctx St W SP t := hs.env.keep (fun r hr => gts r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> decide) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> decide)) (by rw [spt, sp₁]) (by rw [rdt, rd₁]) (by rw [wrt, wr₁])
    have hH : blockAt t.mem (Ctx + BitVec.ofNat 64 240) = H := by
      rw [blockAt_frame ft fun r hr => (tbl_ctx L r hr).sub_left (Lay.ctxSub (by decide)), hs.hH]
    have hm : cond to (t.gpr .x15 = O ∧ (⟨D, n⟩ : Region).Disjoint ⟨O, n⟩) (O = D) := by
      have := hs.mode
      cases to with
      | false => exact this
      | true => exact ⟨by rw [gts _ (by decide) (by decide)]; exact this.1, this.2⟩
    refine hk t (kpre_of L het (by rw [gts _ (by decide) (by decide), hs.x22]) hs.rounds
      (by rw [gts _ (by decide) (by decide), hs.x23]) (by rw [gts _ (by decide) (by decide), hs.x26])
      (hs.src.of_eq (by rw [rdt, rd₁]) (by rw [wrt, wr₁])) (hs.out.of_eq (by rw [rdt, rd₁]) (by rw [wrt, wr₁]))
      hm h1 (hH ▸ tok)) het ft gts (by rw [spt, sp₁]) (by rw [rdt, rd₁]) (by rw [wrt, wr₁])

/-- `SMid`, from what the loops leave. -/
theorem smid_of {H : Block} {x : List Byte} {icb : Block} {R : Nat} {D O : Addr} {n : Nat} {to : Bool}
    {s t t' : State} {c : Mem → List Byte} (hs : SInM Wn Ctx St W SP H x icb R D O n to s)
    (het : Env Wn Ctx St W SP t)
    (ft : Frame [tblR W] s.mem t.mem) (gt : ∀ r, r ≠ .x5 → r ≠ .x9 → t.gpr r = s.gpr r)
    (spt : t.sp = s.sp) (rdt : t.rd = s.rd) (wrt : t.wr = s.wr)
    (pd : blocksAt t'.mem (Gcm.AArch64.Stitch.op t to) (8 * Gcm.AArch64.Stitch.nb t) =
        Spec.Gcm.ctr32 (Gcm.AArch64.Stitch.ciph t) (Gcm.AArch64.Stitch.icb t)
          (blocksAt t.mem (Gcm.AArch64.Stitch.dp t) (8 * Gcm.AArch64.Stitch.nb t)))
    (pc : blockAt t'.mem (Gcm.AArch64.Stitch.stp t + BitVec.ofNat 64 48) =
        Nat.repeat Spec.Gcm.inc32 (8 * Gcm.AArch64.Stitch.nb t) (Gcm.AArch64.Stitch.icb t))
    (pf : Frame [Gcm.AArch64.Stitch.yR t, Gcm.AArch64.Stitch.cR t, Gcm.AArch64.Stitch.oR t to] t.mem t'.mem)
    (pg : ∀ r, r ∉ Gcm.AArch64.Stitch.kRegsT true → r ∉ linkRegs → t'.gpr r = t.gpr r) (psp : t'.sp = t.sp) (prd : t'.rd = t.rd)
    (pwr : t'.wr = t.wr) (hy : blockAt t'.mem (St + BitVec.ofNat 64 16) = ghash H (blocks (x ++ c t'.mem))) :
    SMid Wn Ctx St W SP H x icb R D O n c s t' := by
  obtain hWn := het.perm.hWn
  have hn := hs.src.lt
  have hR := hs.rounds
  have hRb : 16 * (R + 1) ≤ 256 := by omega_arith
  have e20 : t.gpr .x20 = St := het.x20
  have e21 : t.gpr .x21 = Ctx := het.x21
  have e22 : t.gpr .x22 = BitVec.ofNat 64 R := by rw [gt _ (by decide) (by decide), hs.x22]
  have e23 : t.gpr .x23 = D := by rw [gt _ (by decide) (by decide), hs.x23]
  have e26 : t.gpr .x26 = BitVec.ofNat 64 n := by rw [gt _ (by decide) (by decide), hs.x26]
  have hop : Gcm.AArch64.Stitch.op t to = O := by
    have := hs.mode
    cases to with
    | false => exact e23.trans this.symm
    | true => exact (gt _ (by decide) (by decide)).trans this.1
  rw [hop] at pd
  simp only [Gcm.AArch64.Stitch.oR, hop] at pf
  simp only [Gcm.AArch64.Stitch.stp, Gcm.AArch64.Stitch.dp, Gcm.AArch64.Stitch.nb, Gcm.AArch64.Stitch.kc,
    Gcm.AArch64.Stitch.rounds, Gcm.AArch64.Stitch.icb, Gcm.AArch64.Stitch.ciph, Gcm.AArch64.Stitch.ksch,
    Gcm.AArch64.Stitch.yR, Gcm.AArch64.Stitch.cR, e20, e21, e22, e23, e26,
    toNat_ofNat_of_lt hn, toNat_ofNat_of_lt (show R < 2 ^ 64 by omega_arith)] at pd pc pf
  have hk : bytesAt t.mem Ctx (16 * (R + 1)) = bytesAt s.mem Ctx (16 * (R + 1)) :=
    bytesAt_frame ft (fun r hr => (tbl_ctx L r hr).sub_left (Region.sub_prefix hRb)) (by omega_arith)
  have hpn : pre n ≤ n := Nat.mul_div_le n 128
  have hD : ∀ r ∈ [tblR W], (⟨D, pre n⟩ : Region).Disjoint r := fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact (hs.src.w.sub_left (Region.sub_prefix hpn)).sub_right (Lay.wSub (by have := het.perm.hWn; omega))
  have hcb : blockAt t.mem (St + BitVec.ofNat 64 48) = icb := by
    rw [blockAt_frame ft (tbl_st L (by decide)), hs.cb]
  rw [hk] at pd
  obtain ⟨hd, hc⟩ := Proof.Gcm.ctr_wholeTo (ks := St + BitVec.ofNat 64 64) (ciph := ciphOf s.mem Ctx R) (icb := icb)
    (Proof.Gcm.ctr_zero _ _ _ _ hcb) (by decide) pd pc
  rw [show 16 * (8 * (n / 128)) = pre n by simp only [pre]; omega_arith] at hd hc
  rw [Nat.zero_add] at hc
  have g' : ∀ r, r ∉ [Reg.x5, .x9, .x10, .x11, .x12, .x13, .x14, .x15] → (hl : r ∉ linkRegs := by decide) → t'.gpr r = s.gpr r := fun r hr hl => by
    have h59 : r ≠ .x5 ∧ r ≠ .x9 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; exact ⟨hr.1, hr.2.1⟩
    rw [pg r (notMem_k15 hr) hl, gt r h59.1 h59.2]
  refine ⟨het.keep (fun r hr => pg r (Gcm.AArch64.Stitch.notMem_kRegsT _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> decide)) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> decide)) psp prd pwr, (fun r hr hl => g' r hr hl), ?_, hc, hy, ?_,
    by rw [psp, spt], by rw [prd, rdt], by rw [pwr, wrt]⟩
  · rw [hd, bytesAt_frame ft hD (by omega_arith)]
  · refine (ft.mono fun r hr => ?_).trans (pf.mono fun r hr => ?_)
    · simp only [List.mem_singleton] at hr; subst hr; simp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> simp

/-- `open`'s interleaved loop, from the text at `D` to `O`: over it, or out of
place. -/
theorem stitchDM_ok (gh : Gh8Ok) {H : Block} {x : List Byte} {icb : Block} {R : Nat} {D O : Addr} {n : Nat}
    {to : Bool} {s : State} {tb : List Instr} (htb : TbOk Wn Ctx St W SP H tb s)
    (hs : SInM Wn Ctx St W SP H x icb R D O n to s) (hWn : 768 ≤ Wn ∧ Wn ≤ 2560 := by first | with_reducible assumption | decide) :
    WP isa (Impl.AesGcm.AArch64.Stitch.stitched [] tb (Impl.Gcm.AArch64.Stitch.dec to)) s
      (SMid Wn Ctx St W SP H x icb R D O n (fun _ => bytesAt s.mem D (pre n)) s) := by
  refine stitch_core L htb hs (fun hz m => by simp only [pre, hz]; rfl)
    fun t hp het ft gt spt rdt wrt => WP.mono (Gcm.AArch64.Stitch.decM_ok hp gh) fun t' q => ?_
  have hn := hs.src.lt
  have py := q.y
  have hH : blockAt t.mem (Ctx + BitVec.ofNat 64 240) = H := by
    rw [blockAt_frame ft fun r hr => (tbl_ctx L r hr).sub_left (Lay.ctxSub (by decide)), hs.hH]
  have hY : blockAt t.mem (St + BitVec.ofNat 64 16) = ghash H (blocks x) := by
    rw [blockAt_frame ft (tbl_st L (by decide)), hs.y]
  have hpn : pre n ≤ n := Nat.mul_div_le n 128
  have hD : bytesAt t.mem D (pre n) = bytesAt s.mem D (pre n) := bytesAt_frame ft (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact (hs.src.w.sub_left (Region.sub_prefix hpn)).sub_right (Lay.wSub (by have := L.hWn; omega))) (by omega_arith)
  simp only [Gcm.AArch64.Stitch.stp, Gcm.AArch64.Stitch.dp, Gcm.AArch64.Stitch.nb, Gcm.AArch64.Stitch.kc,
    Gcm.AArch64.Stitch.hk, Gcm.AArch64.Stitch.y₀, het.x20, het.x21, gt .x23 (by decide) (by decide),
    gt .x26 (by decide) (by decide), hs.x23, hs.x26, toNat_ofNat_of_lt hn, hH, hY] at py
  refine smid_of L hs het ft gt spt rdt wrt q.data q.ctr q.frame (fun r hr hl => q.gpr r (fun h => (List.mem_append.1 h).elim hr hl)) q.sp q.rd q.wr ?_
  rw [py, Proof.Gcm.blocksAt_eq, show 16 * (8 * (n / 128)) = pre n by simp only [pre]; omega_arith, hD, Spec.Gcm.ghash,
    Spec.Gcm.ghash, blocks_append hs.xm, Proof.Gcm.ghashFrom_append]

end

/-! ## The rest's pointers and counts -/

theorem shl7 {q : Nat} (h : 128 * q < 2 ^ 64) : BitVec.ofNat 64 q <<< 7 = BitVec.ofNat 64 (128 * q) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show q < 2 ^ 64 by omega_arith)]
  omega_arith

theorem whole_eq {u : State} {n : Nat} (h26 : u.gpr .x26 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    (u.gpr .x26 >>> 7) <<< 7 = BitVec.ofNat 64 (pre n) := by
  rw [h26, Gcm.AArch64.Stitch.ushr7 hn, shl7 (by have := Nat.mul_div_le n 128; omega_arith)]

/-- `open`'s pointers past the first bytes. -/
theorem afterD_ok {u : State} {D : Addr} {n : Nat} (h23 : u.gpr .x23 = D)
    (h26 : u.gpr .x26 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    ∃ t, runBlock isa (Impl.AesGcm.AArch64.Stitch.whole ++
      ([.add .x .x23 .x23 .x9, .sub .x .x24 .x26 .x9, Impl.AesGcm.AArch64.imm .x25 0] : List Instr)) u = some t ∧
      t.gpr .x23 = D + BitVec.ofNat 64 (pre n) ∧
      t.gpr .x24 = BitVec.ofNat 64 (n - pre n) ∧ t.gpr .x25 = BitVec.ofNat 64 0 ∧
      Regs [.x9, .x23, .x24, .x25] u t := by
  have e9 := whole_eq h26 hn
  have hp : pre n ≤ n := Nat.mul_div_le n 128
  refine ⟨_, by arun [Impl.AesGcm.AArch64.Stitch.whole], ?_⟩
  refine ⟨?_, ?_, ?_, ⟨by others_tac, rfl, rfl, rfl, rfl⟩⟩
  · simp [gpr_write, e9, h23]
  · rw [h26] at e9
    simp [gpr_write, h26]
    rw [e9, Offset.ofNat_sub_ofNat hp]
  · simp [gpr_write]

end VG.Proof.AesGcm.AArch64.Stitch
