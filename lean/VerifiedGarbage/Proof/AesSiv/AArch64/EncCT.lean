module

public import VerifiedGarbage.Proof.AesSiv.AArch64.Ctr
public import VerifiedGarbage.Proof.AesSiv.AArch64.Open
public import VerifiedGarbage.Spec.Siv.Contract
import VerifiedGarbage.Proof.AesCcm.Mac
import VerifiedGarbage.Proof.AesSiv.AArch64.Call
import VerifiedGarbage.Proof.AesSiv.AArch64.Finish
import VerifiedGarbage.Proof.AesSiv.AArch64.FinishLong
import VerifiedGarbage.Proof.AesSiv.AArch64.Init
import VerifiedGarbage.Proof.AesSiv.AArch64.S2vAd
import VerifiedGarbage.Proof.AesSiv.Ctr32
import VerifiedGarbage.Proof.AesSiv.Key
import VerifiedGarbage.Proof.AesSiv.Words
import VerifiedGarbage.Proof.Cmac.Dbl32
import VerifiedGarbage.Proof.Cmac.Spec
import VerifiedGarbage.Proof.CmacAes.AArch64.UpdateCorrect
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.Lit
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.RelCT
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Gcm.Stream
meta import VerifiedGarbage.Impl.Aes.AArch64.Alloc
meta import VerifiedGarbage.Proof.AesCcm.Mac
meta import VerifiedGarbage.Proof.AesSiv.AArch64.Call
meta import VerifiedGarbage.Proof.AesSiv.AArch64.Ctr
meta import VerifiedGarbage.Proof.AesSiv.AArch64.Finish
meta import VerifiedGarbage.Proof.AesSiv.AArch64.FinishLong
meta import VerifiedGarbage.Proof.AesSiv.AArch64.Init
meta import VerifiedGarbage.Proof.AesSiv.AArch64.Open
meta import VerifiedGarbage.Proof.AesSiv.AArch64.S2vAd
meta import VerifiedGarbage.Proof.AesSiv.Ctr32
meta import VerifiedGarbage.Proof.AesSiv.Key
meta import VerifiedGarbage.Proof.AesSiv.Words
meta import VerifiedGarbage.Proof.Cmac.Dbl32
meta import VerifiedGarbage.Proof.Cmac.Spec
meta import VerifiedGarbage.Proof.CmacAes.AArch64.UpdateCorrect
meta import VerifiedGarbage.Proof.Framework.AArch64.Exec
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
meta import VerifiedGarbage.Proof.Framework.AArch64.RelCT
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.Gcm.Stream

/-!
# AES-SIV on AArch64: `vg_aes_siv_encrypt` and `vg_aes_siv_decrypt`

Both save the registers in the working space and keep the arguments in
callee-saved registers (`encPre`), start S2V into `D = W + dOff` with the
CMAC of the zero block (`start_wp`), absorb the components of associated
data, one per iteration (`ads_wp`), and then go on as `sealTail_wp` and
`openTail_wp` say from S2V's state. The save also leaves the address of
`siv` at `W + 248` (`SivArg`), from which `encrypt` copies the IV to `siv`
at its end and `decrypt` the received IV to the working space after S2V of
the associated data (`sivIn_wp`).

The proofs are on the state whose writable regions are the data, `siv` for
`encrypt`, and the working space, with `D` in it (`EPre`); `Frame.lean` moves
them to the shared contracts with the working space on the stack.
-/

@[expose] public section

namespace VG.Proof.AesSiv.AArch64

open VG VG.AArch64 VG.AArch64.RegUpd VG.Impl.AesSiv.AArch64
open VG.Impl.CmacAes.AArch64 (mov)
open VG.Proof.CmacAes.AArch64 (k0 mn)
open VG.Proof.CmacAes.Stream.AArch64 (FArgs toNat_ofNat toNat_add_lt eval_zero eval_nonzero)

/-- What `encrypt` and `decrypt` need of their arguments, on the state with
narrowed permissions: the key context `C`, the rounds `R`, the `N`
descriptors at `A`, the data `P` (`L` bytes), the working space `W`, and
S2V's state `D` at `W + dOff`. Each component a descriptor
lists is a message as the data is (`comps`). -/
structure EPre (Nw : Nat) (s₀ : State) (C A P W D : Addr) (R N L : Nat) : Prop where
  env : Env Nw s₀ C D P W R L
  c_d : (⟨C, 512⟩ : Region).Disjoint ⟨D, 16⟩
  cp : (⟨C, 512⟩ : Region).Disjoint ⟨P, L⟩
  pw : (⟨P, L⟩ : Region) ∈ s₀.wr
  x0 : s₀.gpr .x0 = C
  x1 : s₀.gpr .x1 = BitVec.ofNat 64 R
  x2 : s₀.gpr .x2 = A
  x3 : s₀.gpr .x3 = BitVec.ofNat 64 N
  x4 : s₀.gpr .x4 = P
  x5 : s₀.gpr .x5 = BitVec.ofNat 64 L
  x7 : s₀.gpr .x7 = W
  descIn : (⟨A, N * 16⟩ : Region) ∈ s₀.rd ++ s₀.wr
  desc_w : (⟨A, N * 16⟩ : Region).Disjoint ⟨W, 272 + Nw⟩
  desc_d : (⟨A, N * 16⟩ : Region).Disjoint ⟨D, 16⟩
  wA : A.toNat + N * 16 ≤ 2 ^ 64
  comps : ∀ r ∈ Sig.listed 64 s₀.mem .u8 A N, Env Nw s₀ C D r.base W R r.len

variable {Nw : Nat} {s₀ : State} {C A P W D : Addr} {R N L : Nat}

/-- `D` is writable. -/
theorem EPre.covD (h : EPre Nw s₀ C A P W D R N L) : Covers [⟨D, 16⟩] s₀.wr := by
  rw [h.env.hD]; exact cov_off h.env.workIn (by have := h.env.big; simp only [dOff]; omega)

theorem EPre.inD (h : EPre Nw s₀ C A P W D R N L) {d n : Nat} (hd : d + n ≤ 16) :
    InRegions s₀.wr (D + BitVec.ofNat 64 d) n :=
  h.covD _ _ ⟨⟨D, 16⟩, List.mem_singleton_self _, Offset.contains_base _ hd (by omega_arith)⟩

theorem EPre.N_lt (h : EPre Nw s₀ C A P W D R N L) : N < 2 ^ 64 := by have := h.wA; omega_arith

/-! ## The save and S2V's first state -/

/-- The memory after the save and the zeroing of the zero block and `D`. -/
def startMem (s₀ : State) (W D : Addr) : Mem :=
  Proof.Cmac.zero2 (Proof.Cmac.zero2 (Spill.saveMem s₀.mem W s₀.gpr saved) (W + BitVec.ofNat 64 zOff)) D

theorem saved_ge : ∀ p ∈ saved, 160 ≤ p.2 ∧ p.2 + 8 ≤ 256 := by decide

/-- The registers after the save and the moves of the arguments. -/
structure Started (s₀ : State) (C A P W D : Addr) (R N L : Nat) (s : State) : Prop where
  x0 : s.gpr .x0 = C
  x1 : s.gpr .x1 = BitVec.ofNat 64 R
  x2 : s.gpr .x2 = D
  x3 : s.gpr .x3 = W + BitVec.ofNat 64 zOff
  x4 : s.gpr .x4 = BitVec.ofNat 64 16
  x5 : s.gpr .x5 = W + BitVec.ofNat 64 csOff
  x19 : s.gpr .x19 = W
  x20 : s.gpr .x20 = C
  x21 : s.gpr .x21 = BitVec.ofNat 64 R
  x24 : s.gpr .x24 = A
  x25 : s.gpr .x25 = BitVec.ofNat 64 N
  x26 : s.gpr .x26 = P
  x27 : s.gpr .x27 = BitVec.ofNat 64 L
  sp : s.sp = s₀.sp
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  mem : s.mem = startMem s₀ W D

theorem start_ok (h : EPre Nw s₀ C A P W D R N L) :
    WP isa (.block (encPre ++ startPre)) s₀ (Started s₀ C A P W D R N L) := by
  have e := h.env
  have hwD := e.wD
  have inD (d : Nat) (hd : d + 8 ≤ 16) : InRegions s₀.wr (W + BitVec.ofNat 64 (dOff + d)) 8 := by
    rw [← Offset.add_add, ← e.hD]; exact h.inD hd
  obtain z₀ := e.inW (s := s₀) rfl (d := zOff) (n := 8) (by have := sivOffs; omega)
  obtain z₁ := e.inW (s := s₀) rfl (d := zOff + 8) (n := 8) (by have := sivOffs; omega)
  obtain d₀ := inD 0 (by decide)
  obtain d₁ := inD 8 (by decide)
  rw [Nat.add_zero] at d₀
  rw [show encPre ++ startPre = Spill.saveCode .x7 saved ++
    ([mov .x19 .x7, mov .x20 .x0, mov .x21 .x1, mov .x24 .x2, mov .x25 .x3, mov .x26 .x4, mov .x27 .x5] ++
      startPre) from rfl]
  refine Spill.save_ok (fun p hp => saved_fits.1 p hp) (fun p hp => by
    have := saved_bound p hp; rw [h.x7]; exact e.inW rfl (by omega_arith)) ?_
  refine WP.of_runBlock ⟨_, by
    simp (config := {decide := true}) only [startPre, mov, List.cons_append, List.nil_append, runBlock_cons,
      runStep_some, runBlock_nil, exec, addr, State.store, Size.bytes, Size.bits, State.read, gpr_write,
      mem_write, rd_write, wr_write, ite_true, ite_false, Option.bind_some, BitVec.setWidth_eq, k0, h.x7, z₀, z₁,
      d₀, d₁]
    rfl, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, ?_⟩
  all_goals try simp only [reduceCtorEq, ↓reduceIte, gpr_write, h.x0, h.x1, h.x2, h.x3,
    h.x4, h.x5, Proof.CmacAes.Stream.AArch64.mz16, e.hD, BitVec.setWidth_eq]
  simp only [mem_write, startMem, Proof.Cmac.zero2, Mem.writeW, Proof.CmacAes.Stream.AArch64.mz0, Offset.add_add]
  rfl

/-- The arguments of `vg_cmac_aes_finalize` for S2V's first state: the
context as the key, the state `D`, the zero block at `W + 16` and the working
space at `W + 256`. -/
theorem Started.fargs (h : EPre Nw s₀ C A P W D R N L) {s : State} (hs : Started s₀ C A P W D R N L s) :
    FArgs s C D (W + BitVec.ofNat 64 zOff) (W + BitVec.ofNat 64 csOff) 16 R Nw :=
  h.env.fargs' hs.rd hs.wr (h.env.dS (by have := sivOffs; omega) (by have := sivOffs; omega)) h.c_d h.env.wD
    h.covD (h.env.dS (d := zOff) (n := 16) (by have := sivOffs; omega) (by have := sivOffs; omega)).symm
    (Offset.disjoint W (by have := sivOffs; omega) (by decide) (by have := h.env.wW; omega_arith))
    (by rw [toNat_add_lt W h.env.wW (show zOff < 272 + Nw by have := sivOffs; omega)]; have := h.env.wW; simp only [zOff]; omega_arith)
    (Covers.right (cov_off h.env.workIn (by simp [zOff] <;> omega))) (by decide)
    hs.x0 hs.x1 hs.x2 hs.x3 hs.x4 hs.x5

/-- The last block of the zero block, with `K1` from memory: `K1 ⊕ 0`, and
XORing it into the zero state leaves it. -/
theorem xor_lastBlock_zeros (m : Mem) (p : Addr) (k2 : List Byte) :
    Spec.Cmac.xor (Spec.Cmac.lastBlock 16 (Spec.Aes.bytesAt m p 16) k2 (Spec.Cmac.zeros 16)) (Spec.Cmac.zeros 16) =
      Spec.Cmac.lastBlock 16 (Spec.Aes.bytesAt m p 16) k2 (Spec.Cmac.zeros 16) :=
  xor_zeros (by simp [Spec.Cmac.lastBlock, Proof.Cmac.length_zeros, Proof.Cmac.length_xor,
    Proof.Cmac.bytesAt_length])

/-- The state before the `i`-th component of associated data (and, for
`i = N`, after the last): `D` is S2V's state of the first `i`, `x24` and
`x25` the next descriptor's address and how many are left, and the data in
`x26` and `x27`. -/
structure AInv (Nw : Nat) (s₀ : State) (C A P W D : Addr) (R N L : Nat) (i : Nat) (s : State) : Prop where
  x19 : s.gpr .x19 = W
  x20 : s.gpr .x20 = C
  x21 : s.gpr .x21 = BitVec.ofNat 64 R
  x24 : s.gpr .x24 = A + BitVec.ofNat 64 (16 * i)
  x25 : s.gpr .x25 = BitVec.ofNat 64 (N - i)
  x26 : s.gpr .x26 = P
  x27 : s.gpr .x27 = BitVec.ofNat 64 L
  sp : s.sp = s₀.sp
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  le : i ≤ N
  saved : Spill.Saved W s₀.gpr saved s.mem
  frame : Frame [⟨W + BitVec.ofNat 64 16, 256 + Nw⟩, ⟨D, 16⟩] s₀.mem s.mem
  acc : Spec.Aes.bytesAt s.mem D 16 =
    Spec.Siv.s2vAcc (Spec.Siv.ctxMac s₀.mem C R) ((Spec.Siv.components 64 s₀.mem A N).take i)

/-- The save, then S2V's first state `D = AES-CMAC(K1, <zero>)` with
`vg_cmac_aes_finalize` of the zero block from a zero state. -/
theorem start_wp (v : Proof.CmacAes.AArch64.UpdateImpl) (hv : NwOk v Nw) (h : EPre Nw s₀ C A P W D R N L) {s₂ : State}
    (h₂ : Started s₀ C A P W D R N L s₂) :
    WP isa (callFinalize v.ctr.callee v.ctr.suffix) s₂ (AInv Nw s₀ C A P W D R N L 0) := by
  have e := h.env
  obtain hRb : 16 * (R + 1) ≤ 240 := by rcases e.rounds with h | h | h <;> omega_arith
  refine WP.mono (finr_callLe v.ctr _ hv.fin (h₂.fargs h)) fun s₃ h₃ => ?_
  have g₃ (r : Reg) (hr : r ∈ preserved) (h30 : r ≠ .x30) : s₃.gpr r = s₂.gpr r := h₃.saved r hr h30
  -- What the save and S2V's start write.
  obtain fs : Frame [⟨W + BitVec.ofNat 64 16, 256 + Nw⟩, ⟨D, 16⟩] s₀.mem s₂.mem := by
    rw [h₂.mem, startMem]
    refine ((Spill.saveMem_frame (lo := 16) (n := 256 + Nw) (fun p hp => by have := saved_ge p hp; omega_arith)
      (by have := h.env.small; omega) _ _ _).mono (by simp)).trans (((Proof.Cmac.frame_store2 _ _ _).sub fun r hr => ?_).trans
      ((Proof.Cmac.frame_store2 _ _ _).sub fun r hr => ?_))
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_cons_self, Offset.sub W (by have := sivOffs; omega) (by have := sivOffs; omega)⟩
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, fun _ h => h⟩
  have f₃ : Frame [⟨D, 16⟩, ⟨W + BitVec.ofNat 64 csOff, Nw⟩] s₂.mem s₃.mem := h₃.frame
  obtain fall : Frame [⟨W + BitVec.ofNat 64 16, 256 + Nw⟩, ⟨D, 16⟩] s₀.mem s₃.mem :=
    fs.trans (f₃.sub fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, fun _ h => h⟩
      · exact ⟨_, List.mem_cons_self, Offset.sub W (by have := sivOffs; omega) (by have := sivOffs; omega)⟩)
  refine ⟨by rw [g₃ _ (by decide) (by decide), h₂.x19], by rw [g₃ _ (by decide) (by decide), h₂.x20],
    by rw [g₃ _ (by decide) (by decide), h₂.x21], by rw [g₃ _ (by decide) (by decide), h₂.x24, Nat.mul_zero, k0],
    by rw [g₃ _ (by decide) (by decide), h₂.x25, Nat.sub_zero], by rw [g₃ _ (by decide) (by decide), h₂.x26],
    by rw [g₃ _ (by decide) (by decide), h₂.x27], by rw [h₃.sp, h₂.sp], by rw [h₃.rd, h₂.rd],
    by rw [h₃.wr, h₂.wr], Nat.zero_le _, ?_, fall, ?_⟩
  · -- The slots, past what S2V's start writes.
    obtain sv0 := Spill.saveMem_saved saved_fits s₀.mem W s₀.gpr
    obtain sv1 := sv0.frame (Proof.Cmac.frame_store2 (W + BitVec.ofNat 64 zOff) 0 0) fun p hp r hr => by
      have := saved_ge p hp
      simp only [List.mem_singleton] at hr; subst hr
      exact Offset.disjoint W (by simp only [zOff]; omega_arith) (by omega_arith) (by decide)
    obtain sv2 := sv1.frame (Proof.Cmac.frame_store2 D 0 0) fun p hp r hr => by
      have := saved_ge p hp
      simp only [List.mem_singleton] at hr; subst hr
      exact (e.dS (by have := sivOffs; omega) (by have := sivOffs; have := e.small; omega)).symm
    obtain sv : Spill.Saved W s₀.gpr saved s₂.mem := by rw [h₂.mem]; exact sv2
    refine sv.frame f₃ fun p hp r hr => ?_
    have := saved_ge p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (e.dS (by have := sivOffs; omega) (by have := sivOffs; have := e.small; omega)).symm
    · exact Offset.disjoint W (by simp only [csOff]; omega_arith) (by omega_arith) (by have := sivOffs; have := h.env.small; have := h.env.big; omega)
  · -- `CIPH(0 ⊕ (0 ⊕ K1))`, the CMAC of `<zero>`.
    have ctx {d n : Nat} (hd : d + n ≤ 512) :
        Spec.Aes.bytesAt s₂.mem (C + BitVec.ofNat 64 d) n = Spec.Aes.bytesAt s₀.mem (C + BitVec.ofNat 64 d) n :=
      Proof.Cmac.bytesAt_frame fs (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact (e.c_w.sub_left (Offset.sub_base C hd)).sub_right (e.sW (by have := sivOffs; omega))
        · exact h.c_d.sub_left (Offset.sub_base C hd)) (by omega_arith)
    obtain hz : Spec.Aes.bytesAt s₂.mem (W + BitVec.ofNat 64 zOff) 16 = Spec.Cmac.zeros 16 := by
      obtain fr : Frame [⟨D, 16⟩] (Proof.Cmac.zero2 (Spill.saveMem s₀.mem W s₀.gpr saved) (W + BitVec.ofNat 64 zOff))
          (startMem s₀ W D) := Proof.Cmac.frame_store2 _ _ _
      rw [h₂.mem, Proof.Cmac.bytesAt_frame fr (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact (e.dS (d := zOff) (n := 16) (by have := sivOffs; omega) (by have := sivOffs; omega)).symm) (by decide)]
      exact Proof.Cmac.zero2_bytes _ _
    obtain hd : Spec.Aes.bytesAt s₂.mem D 16 = Spec.Cmac.zeros 16 := by
      rw [h₂.mem, startMem]; exact Proof.Cmac.zero2_bytes _ _
    obtain hk1 := ctx (d := 240) (n := 16) (by decide)
    obtain hk2 := ctx (d := 256) (n := 16) (by decide)
    obtain hs := ctx (d := 0) (n := 16 * (R + 1)) (by omega_arith)
    rw [k0] at hs
    rw [List.take_zero, h₃.out, mn, hz, hd, hk1, hk2, hs, Spec.Siv.s2vAcc, List.foldl_nil, Spec.Siv.s2vStart,
      Spec.Siv.ctxMac, Spec.Siv.schedCiph, show Spec.Siv.zero = [] ++ Spec.Cmac.zeros 16 from rfl,
      Siv.macWith_split _ _ _ rfl (by decide) (Or.inl rfl), chain_blocks_nil,
      Proof.Cmac.xor_comm (Spec.Cmac.zeros 16)]
    simp only [xor_lastBlock_zeros]
    rfl

/-! ## The components of associated data -/

/-- The slice the `i`-th descriptor at `A` lists. -/
def comp (m : Mem) (A : Addr) (i : Nat) : Region :=
  ⟨m.readW (A + BitVec.ofNat 64 (16 * i)) 64, (m.readW (A + BitVec.ofNat 64 (16 * i + 8)) 64).toNat⟩

theorem listed_getElem (m : Mem) (A : Addr) {N i : Nat} (hi : i < N) :
    (Sig.listed 64 m .u8 A N)[i]'(by simp [Sig.listed, hi]) = comp m A i := by
  simp only [Sig.listed, List.getElem_map, List.getElem_range, BitVec.setWidth_eq, Elem.size, Nat.mul_one, comp,
    Offset.add_add]
  rw [Nat.mul_comm]

theorem comp_mem (m : Mem) (A : Addr) {N i : Nat} (hi : i < N) : comp m A i ∈ Sig.listed 64 m .u8 A N := by
  rw [← listed_getElem m A hi]; exact List.getElem_mem _

theorem components_take_succ (m : Mem) (A : Addr) {N i : Nat} (hi : i < N) :
    (Spec.Siv.components 64 m A N).take (i + 1) =
      (Spec.Siv.components 64 m A N).take i ++ [Spec.Aes.bytesAt m (comp m A i).base (comp m A i).len] := by
  obtain hl : i < (Spec.Siv.components 64 m A N).length := by simp [Spec.Siv.components, Sig.listed, hi]
  rw [List.take_add_one, List.getElem?_eq_getElem hl, Option.toList_some]
  simp only [Spec.Siv.components, List.getElem_map, listed_getElem m A hi]

theorem s2vAcc_snoc (mac : List Byte → List Byte) (xs : List (List Byte)) (x : List Byte) :
    Spec.Siv.s2vAcc mac (xs ++ [x]) = Spec.Siv.s2vStep mac (Spec.Siv.s2vAcc mac xs) x := by
  simp [Spec.Siv.s2vAcc, List.foldl_append]

/-- The descriptors are as on entry. -/
theorem AInv.desc (h : EPre Nw s₀ C A P W D R N L) {i : Nat} {s : State} (hi : AInv Nw s₀ C A P W D R N L i s) {d : Nat}
    (hd : d + 8 ≤ N * 16) : s.mem.readW (A + BitVec.ofNat 64 d) 64 = s₀.mem.readW (A + BitVec.ofNat 64 d) 64 :=
  hi.frame.readW (Offset.contains_base A hd (by have := h.wA; omega_arith)) (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact h.desc_w.sub_right (h.env.sW (by have := sivOffs; omega))
    · exact h.desc_d) (by decide)

/-- The component's address and length from its descriptor. -/
theorem adNext_wp (h : EPre Nw s₀ C A P W D R N L) {i : Nat} (hiN : i < N) {s : State}
    (hi : AInv Nw s₀ C A P W D R N L i s) :
    WP isa (.block adNext) s fun s' =>
      Regs s₀ C D (comp s₀.mem A i).base W R (comp s₀.mem A i).len s' ∧
      (∀ r, r ≠ .x22 → r ≠ .x23 → s'.gpr r = s.gpr r) ∧ s'.mem = s.mem := by
  obtain c₀ : InRegions (s.rd ++ s.wr) (s.gpr .x24 + BitVec.ofNat 64 0) 8 := by
    rw [hi.rd, hi.wr, hi.x24, k0]
    exact ⟨_, h.descIn, Offset.contains_base A (by omega_arith) (by have := h.wA; omega_arith)⟩
  obtain c₈ : InRegions (s.rd ++ s.wr) (s.gpr .x24 + BitVec.ofNat 64 8) 8 := by
    rw [hi.rd, hi.wr, hi.x24, Offset.add_add]
    exact ⟨_, h.descIn, Offset.contains_base A (by omega_arith) (by have := h.wA; omega_arith)⟩
  obtain d₀ := hi.desc h (d := 16 * i) (by omega_arith)
  obtain d₈ := hi.desc h (d := 16 * i + 8) (by omega_arith)
  rw [adNext]
  refine WP.of_runBlock ⟨_, by
    rw [runBlock_cons, exec_ldr_x (by decide) c₀, runStep_some, runBlock_cons,
      exec_ldr_x (by decide) (by simpa only [gpr_write, rd_write, wr_write, reduceCtorEq, ite_false] using c₈),
      runStep_some, runBlock_nil], ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, hi.sp, hi.rd, hi.wr⟩
    all_goals simp only [gpr_write, reduceCtorEq, ite_true, ite_false, hi.x19, hi.x20, hi.x21, mem_write, hi.x24,
      Offset.add_add, Nat.add_zero, BitVec.setWidth_eq, comp, d₀, d₈]
    exact Proof.CmacAes.Stream.AArch64.ofNat_toNat_eq rfl
  · intro r a b; simp [gpr_write, a, b]
  · rfl

/-- One component: its descriptor read (`adNext_wp`), its CMAC into the
working space (`cmacOf_wp`) and the step of S2V (`adStep_wp`). -/
theorem adBody_wp (v : Proof.CmacAes.AArch64.UpdateImpl) (hv : NwOk v Nw) (h : EPre Nw s₀ C A P W D R N L) {i : Nat} (hiN : i < N)
    {s : State} (hi : AInv Nw s₀ C A P W D R N L i s) :
    WP isa (.seq (.block adNext) (.seq (cmacOf v.callee v.ctr.callee v.ctr.suffix stOff) (.block adStep))) s
      fun s' => AInv Nw s₀ C A P W D R N L (i + 1) s' := by
  have e := h.env
  have hN := h.N_lt
  obtain hRb : 16 * (R + 1) ≤ 240 := by rcases e.rounds with h | h | h <;> omega_arith
  obtain hQ := h.comps _ (comp_mem s₀.mem A hiN)
  refine WP.seq (WP.mono (adNext_wp h hiN hi) fun s₁ ⟨hr₁, g₁, m₁⟩ => ?_)
  refine WP.seq (WP.mono (cmacOf_wp v hv hQ hr₁) fun s₂ h₂ => ?_)
  have hr₂ := h₂.regs
  refine WP.mono (adStep_wp hr₂.x19 e.hD (by rw [hr₂.wr]; exact e.workIn) e.small) fun s₃ ⟨g₃, x24₃, x25₃, sp₃, rd₃, wr₃, acc₃, f₃⟩ => ?_
  obtain f₂ : Frame [⟨W + BitVec.ofNat 64 128, 16⟩, ⟨W + BitVec.ofNat 64 272, Nw⟩] s.mem s₂.mem := m₁ ▸ h₂.frame
  have k₂ (r : Reg) (hr : r ∈ [Reg.x24, .x25, .x26, .x27]) : s₂.gpr r = s.gpr r := by
    rw [h₂.hold r hr, g₁ r (dec_ne (by decide) hr) (dec_ne (by decide) hr)]
  have g₃' (r : Reg) (hr : r ∈ [Reg.x19, .x20, .x21, .x26, .x27]) : s₃.gpr r = s₂.gpr r :=
    g₃ r (dec_ne (by decide) hr) (dec_ne (by decide) hr) (dec_ne (by decide) hr) (dec_ne (by decide) hr)
      (dec_ne (by decide) hr) (dec_ne (by decide) hr)
  obtain sub₂ : ∀ r ∈ [(⟨W + BitVec.ofNat 64 128, 16⟩ : Region), ⟨W + BitVec.ofNat 64 272, Nw⟩],
      ∃ r' ∈ [(⟨W + BitVec.ofNat 64 16, 256 + Nw⟩ : Region), ⟨D, 16⟩], Region.Sub r r' := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_cons_self, Offset.sub W (by have := sivOffs; omega) (by have := sivOffs; omega)⟩
    · exact ⟨_, List.mem_cons_self, Offset.sub W (by have := sivOffs; omega) (by have := sivOffs; omega)⟩
  refine ⟨by rw [g₃' _ (by decide), hr₂.x19], by rw [g₃' _ (by decide), hr₂.x20],
    by rw [g₃' _ (by decide), hr₂.x21], ?_, ?_, by rw [g₃' _ (by decide), k₂ _ (by decide), hi.x26],
    by rw [g₃' _ (by decide), k₂ _ (by decide), hi.x27], by rw [sp₃, hr₂.sp], by rw [rd₃, hr₂.rd],
    by rw [wr₃, hr₂.wr], hiN, ?_, ?_, ?_⟩
  · rw [x24₃, k₂ _ (by decide), hi.x24, Offset.add_add, Nat.mul_succ]
  · rw [x25₃, k₂ _ (by decide), hi.x25, Offset.ofNat_sub_ofNat (by omega_arith), Nat.sub_sub]
  · refine (hi.saved.frame f₂ fun p hp r hr => ?_).frame f₃ fun p hp r hr => ?_
    · have := saved_ge p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact Offset.disjoint W (by omega_arith) (by omega_arith) (by omega_arith)
      · exact Offset.disjoint W (by omega_arith) (by omega_arith) (by have := e.small; omega)
    · have := saved_ge p hp
      simp only [List.mem_singleton] at hr; subst hr
      exact (e.dS (by have := sivOffs; omega) (by have := sivOffs; have := e.small; omega)).symm
  · exact (hi.frame.trans (f₂.sub sub₂)).trans (f₃.sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, fun _ h => h⟩)
  · -- `D = dbl(D) ⊕ CMAC(Sᵢ)`.
    obtain dD : Spec.Aes.bytesAt s₂.mem D 16 = Spec.Aes.bytesAt s.mem D 16 :=
      Proof.Cmac.bytesAt_frame f₂ (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact e.dS (by have := sivOffs; omega) (by have := sivOffs; have := e.small; omega)
        · exact e.dS (by have := sivOffs; omega) (by have := sivOffs; have := e.small; omega)) (by decide)
    obtain hf3 : ∀ r ∈ [(⟨W + BitVec.ofNat 64 16, 256 + Nw⟩ : Region), ⟨D, 16⟩], (⟨C, 512⟩ : Region).Disjoint r := by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact e.c_w.sub_right (e.sW (by have := sivOffs; omega))
      · exact h.c_d
    obtain hq3 : ∀ r ∈ [(⟨W + BitVec.ofNat 64 16, 256 + Nw⟩ : Region), ⟨D, 16⟩],
        (⟨(comp s₀.mem A i).base, (comp s₀.mem A i).len⟩ : Region).Disjoint r := by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hQ.p_w.sub_right (e.sW (by have := sivOffs; omega))
      · exact hQ.d_p.symm
    have o₂ := h₂.out
    rw [m₁, ctxMac_frame hi.frame hf3 hRb, Proof.Cmac.bytesAt_frame hi.frame hq3 (by have := hQ.lt; omega_arith)] at o₂
    rw [acc₃, dD, o₂, hi.acc, components_take_succ s₀.mem A hiN, s2vAcc_snoc]
    rfl

/-- S2V over all the components, if there are any. -/
theorem ads_wp (v : Proof.CmacAes.AArch64.UpdateImpl) (hv : NwOk v Nw) (h : EPre Nw s₀ C A P W D R N L) {s : State}
    (hs : AInv Nw s₀ C A P W D R N L 0 s) :
    WP isa (s2vAds v.callee v.ctr.callee v.ctr.suffix) s (AInv Nw s₀ C A P W D R N L N) := by
  have hN := h.N_lt
  obtain ev := eval_zero (s := s) (r := .x25) (x := N) hN (by rw [hs.x25, Nat.sub_zero])
  refine WP.ite (decide (N = 0)) ev (fun hb => WP.block_nil ?_) (fun hb => ?_)
  · have hN0 : N = 0 := of_decide_eq_true hb
    subst hN0; exact hs
  obtain hN0 : 0 < N := Nat.pos_of_ne_zero (of_decide_eq_false hb)
  refine WP.loop (M := isa) (c := .nonzero .x .x25)
    (fun (n : Nat) (t : State) => ∃ i, n = N - i ∧ i < N ∧ AInv Nw s₀ C A P W D R N L i t) ?_ (N - 0) s
    ⟨0, rfl, hN0, hs⟩
  rintro n t ⟨i, rfl, hiN, hi⟩
  refine WP.mono (adBody_wp v hv h hiN hi) fun t' hi' => ?_
  obtain ev' := eval_nonzero (s := t') (r := .x25) (x := N - (i + 1)) (by omega_arith) hi'.x25
  by_cases he : i + 1 = N
  · refine Or.inl ⟨by rw [ev']; simp [he], he ▸ hi'⟩
  · exact Or.inr ⟨by rw [ev']; simp; omega_arith, N - (i + 1), by omega_arith, i + 1, rfl, by omega_arith, hi'⟩

/-- What S2V of the associated data leaves: the registers as
`sealTail_wp` and `openTail_wp` take them, the saved registers, and `D`. -/
structure SDone (Nw : Nat) (s₀ : State) (C A P W D : Addr) (R N L : Nat) (s : State) : Prop where
  spre : SPre s₀ C D P W R L s
  saved : Spill.Saved W s₀.gpr saved s.mem
  frame : Frame [⟨W + BitVec.ofNat 64 16, 256 + Nw⟩, ⟨D, 16⟩] s₀.mem s.mem
  acc : Spec.Aes.bytesAt s.mem D 16 =
    Spec.Siv.s2vAcc (Spec.Siv.ctxMac s₀.mem C R) (Spec.Siv.components 64 s₀.mem A N)

/-- The data and its length in `x22` and `x23`. -/
theorem adsEnd_wp {s : State} (hs : AInv Nw s₀ C A P W D R N L N s) :
    WP isa (.block [mov .x22 .x26, mov .x23 .x27]) s (SDone Nw s₀ C A P W D R N L) := by
  obtain ⟨s₃, run₃, x22, x23, g₃, sp₃, m₃, rd₃, wr₃⟩ := ctrEnd_ok hs.x26 hs.x27
  refine WP.of_runBlock ⟨s₃, run₃, ⟨⟨?_, ?_, ?_, x22, x23, by rw [sp₃, hs.sp], by rw [rd₃, hs.rd],
    by rw [wr₃, hs.wr]⟩, by rw [g₃ _ (by decide) (by decide), hs.x26], by rw [g₃ _ (by decide) (by decide), hs.x27]⟩,
    m₃ ▸ hs.saved, m₃ ▸ hs.frame, ?_⟩
  · rw [g₃ _ (by decide) (by decide), hs.x19]
  · rw [g₃ _ (by decide) (by decide), hs.x20]
  · rw [g₃ _ (by decide) (by decide), hs.x21]
  · have hl : (Spec.Siv.components 64 s₀.mem A N).length = N := by simp [Spec.Siv.components, Sig.listed]
    rw [m₃, hs.acc, List.take_of_length_le (Nat.le_of_eq hl)]

theorem encS2v_wp (v : Proof.CmacAes.AArch64.UpdateImpl) (hv : NwOk v Nw) (h : EPre Nw s₀ C A P W D R N L) :
    WP isa (encS2v v.callee v.ctr.callee v.ctr.suffix) s₀ (SDone Nw s₀ C A P W D R N L) := by
  exact WP.seq (WP.mono (start_ok h) fun _ h₀ => WP.seq (WP.mono (start_wp v hv h h₀) fun _ h₁ =>
    WP.seq (WP.mono (ads_wp v hv h h₁) fun _ h₂ => adsEnd_wp h₂)))

/-! ## The whole functions -/

/-- The key context, the data and the IV are outside what S2V of the
associated data writes. -/
theorem EPre.sdone_dis (h : EPre Nw s₀ C A P W D R N L) :
    (∀ r ∈ [(⟨W + BitVec.ofNat 64 16, 256 + Nw⟩ : Region), ⟨D, 16⟩], (⟨C, 512⟩ : Region).Disjoint r) ∧
    (∀ r ∈ [(⟨W + BitVec.ofNat 64 16, 256 + Nw⟩ : Region), ⟨D, 16⟩], (⟨P, L⟩ : Region).Disjoint r) ∧
    (∀ r ∈ [(⟨W + BitVec.ofNat 64 16, 256 + Nw⟩ : Region), ⟨D, 16⟩], (⟨W, 16⟩ : Region).Disjoint r) := by
  have e := h.env
  refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;> rcases hr with rfl | rfl
  · exact e.c_w.sub_right (e.sW (by have := sivOffs; omega))
  · exact h.c_d
  · exact e.p_w.sub_right (e.sW (by have := sivOffs; omega))
  · exact e.d_p.symm
  · exact Offset.base_disjoint W (by decide) (by have := e.wW; omega_arith)
  · have := e.dS (d := 0) (n := 16) (by have := sivOffs; omega) (by omega); rw [k0] at this; exact this.symm

variable {T : Addr}

/-- The synthetic IV `T`, whose address is in `x6`: its 16 bytes are apart
from the data, the working space and `D`. -/
structure SivArg (Nw : Nat) (s₀ : State) (P W D T : Addr) (L : Nat) : Prop where
  x6 : s₀.gpr .x6 = T
  tIn : (⟨T, 16⟩ : Region) ∈ s₀.rd ++ s₀.wr
  t_p : (⟨T, 16⟩ : Region).Disjoint ⟨P, L⟩
  t_w : (⟨T, 16⟩ : Region).Disjoint ⟨W, 272 + Nw⟩
  t_d : (⟨T, 16⟩ : Region).Disjoint ⟨D, 16⟩
  wT : T.toNat + 16 ≤ 2 ^ 64

theorem encrypt_wp (v : Proof.CmacAes.AArch64.UpdateImpl) (hv : NwOk v Nw) (h : EPre Nw s₀ C A P W D R N L)
    (hT : SivArg Nw s₀ P W D T L) (hTw : (⟨T, 16⟩ : Region) ∈ s₀.wr) :
    WP isa (encrypt v.callee v.ctr.callee v.ctr.suffix) s₀ fun s' =>
      ((∀ r ∈ preserved, s'.gpr r = s₀.gpr r) ∧ s'.sp = s₀.sp) ∧
      Spec.Siv.encryptWith (Spec.Siv.ctxMac s₀.mem C R) (Spec.Siv.ctxCiph s₀.mem C R)
          (Spec.Siv.components 64 s₀.mem A N) (Spec.Aes.bytesAt s₀.mem P L) =
        (Spec.Aes.bytesAt s'.mem T 16, Spec.Aes.bytesAt s'.mem P L) := by
  have e := h.env
  obtain hRb : 16 * (R + 1) ≤ 240 := by rcases e.rounds with h | h | h <;> omega_arith
  obtain ⟨dC, dP, -⟩ := h.sdone_dis
  refine WP.seq (WP.mono (encS2v_wp v hv h) fun s hs => WP.mono (sealTail_wp v hv e h.cp h.pw hs.spre hs.saved
    hT.x6 hTw hT.t_w hT.t_p hT.wT) fun s' ⟨g', sp', _, out'⟩ => ⟨⟨g', sp'⟩, ?_⟩)
  rw [ctxMac_frame hs.frame dC hRb, ctxCiph_frame hs.frame dC hRb,
    Proof.Cmac.bytesAt_frame hs.frame dP (by have := e.lt; omega_arith), hs.acc] at out'
  rw [Spec.Siv.encryptWith_eq]
  exact out'

/-- The copy of the IV at `T`, whose address is at `W + 248`, to `W`. -/
theorem sivIn_ok {s : State} (h19 : s.gpr .x19 = W)
    (aT : s.mem.readW (W + BitVec.ofNat 64 248) 64 = T)
    (r₂ : InRegions (s.rd ++ s.wr) (W + BitVec.ofNat 64 248) 8)
    (r₀ : InRegions (s.rd ++ s.wr) (T + BitVec.ofNat 64 0) 8) (r₈ : InRegions (s.rd ++ s.wr) (T + BitVec.ofNat 64 8) 8)
    (w₀ : InRegions s.wr (W + BitVec.ofNat 64 0) 8) (w₈ : InRegions s.wr (W + BitVec.ofNat 64 8) 8) :
    ∃ s', runBlock isa sivIn s = some s' ∧
      s'.mem = (s.mem.writeW (W + BitVec.ofNat 64 0) (s.mem.readW (T + BitVec.ofNat 64 0) 64)).writeW
        (W + BitVec.ofNat 64 8)
        ((s.mem.writeW (W + BitVec.ofNat 64 0) (s.mem.readW (T + BitVec.ofNat 64 0) 64)).readW
          (T + BitVec.ofNat 64 8) 64) ∧
      (∀ r, r ≠ .x9 → r ≠ .x10 → s'.gpr r = s.gpr r) ∧ s'.sp = s.sp ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  simp only [Mem.readW, BitVec.setWidth_eq] at aT
  refine ⟨_, by
    simp only [reduceCtorEq, ↓reduceIte, Nat.reduceLT, Nat.reduceMod, Nat.reduceMul, and_self,
      sivIn, runBlock_cons, runStep_some, runBlock_nil, exec, addr, State.load, State.store, Size.bytes, Size.bits,
      State.read, gpr_write, mem_write, rd_write, wr_write, Option.bind_some, Option.map_some, BitVec.setWidth_eq,
      h19, r₂, aT, r₀, r₈, w₀, w₈]
    rfl, ?_, fun r h₁ h₂ => by simp [gpr_write, h₁, h₂], by rfl, by rfl, by rfl⟩
  simp only [Mem.writeW, Mem.readW, BitVec.setWidth_eq, Nat.reduceDiv, Nat.reduceMul]

/-- What `sivIn` keeps of S2V's end, with the received IV now at `W`. -/
theorem sivIn_wp (h : EPre Nw s₀ C A P W D R N L) (hT : SivArg Nw s₀ P W D T L) {s : State}
    (hs : SDone Nw s₀ C A P W D R N L s) :
    WP isa (.block sivIn) s fun s' => SPre s₀ C D P W R L s' ∧ Spill.Saved W s₀.gpr saved s'.mem ∧
      Frame [⟨W, 16⟩] s.mem s'.mem ∧ Spec.Aes.bytesAt s'.mem W 16 = Spec.Aes.bytesAt s₀.mem T 16 := by
  have e := h.env
  have hr := hs.spre.regs
  obtain a₂ : s.mem.readW (W + BitVec.ofNat 64 248) 64 = T := by rw [hs.saved (.x6, 248) (by decide), hT.x6]
  have iT (d : Nat) (hd : d + 8 ≤ 16) : InRegions (s.rd ++ s.wr) (T + BitVec.ofNat 64 d) 8 := by
    rw [hr.rd, hr.wr]; exact ⟨_, hT.tIn, Offset.contains_base T hd (by have := hT.wT; omega_arith)⟩
  obtain ⟨s', run, m', g', sp', rd', wr'⟩ := sivIn_ok hr.x19 a₂ (e.inRW hr.rd hr.wr (d := 248) (n := 8) (by have := sivOffs; omega))
    (iT 0 (by have := sivOffs; omega)) (iT 8 (by have := sivOffs; omega)) (e.inW hr.wr (d := 0) (by have := sivOffs; omega)) (e.inW hr.wr (d := 8) (by have := sivOffs; omega))
  obtain fW : Frame [⟨W, 16⟩] s.mem s'.mem := by rw [m', k0]; exact Proof.Cmac.frame_store2 _ _ _
  refine WP.of_runBlock ⟨s', run, ⟨hr.keep' (fun r hr' => g' r (by rintro rfl; revert hr'; decide)
      (by rintro rfl; revert hr'; decide)) sp' rd' wr', by rw [g' _ (by decide) (by decide), hs.spre.x26],
      by rw [g' _ (by decide) (by decide), hs.spre.x27]⟩,
    hs.saved.frame fW fun p hp r hr' => by
      simp only [List.mem_singleton] at hr'; subst hr'
      exact Offset.disjoint_base W (by have := saved_ge p hp; omega_arith) (by have := saved_ge p hp; have := e.wW; omega_arith),
    fW, ?_⟩
  obtain sp8 : Mem.Sep (T + BitVec.ofNat 64 8) (64 / 8) W (64 / 8) :=
    sep_of_disjoint ((hT.t_w.sub_left (Offset.sub_base T (d := 8) (n := 8) (by decide))).sub_right
      (Region.sub_prefix (len := 16) (by have := sivOffs; omega))) (by decide) (by decide)
  rw [m', k0, k0, Mem.readW_writeW_sep sp8 (by decide), Proof.Cmac.bytesAt_store2, Proof.Cmac.le8_readW,
    Proof.Cmac.le8_readW, ← Proof.Cmac.bytesAt_split]
  exact Proof.Cmac.bytesAt_frame hs.frame (fun r hr' => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl
    · exact hT.t_w.sub_right (e.sW (by have := sivOffs; omega))
    · exact hT.t_d) (by decide)

theorem decrypt_wp (v : Proof.CmacAes.AArch64.UpdateImpl) (hv : NwOk v Nw) (h : EPre Nw s₀ C A P W D R N L)
    (hT : SivArg Nw s₀ P W D T L) :
    WP isa (decrypt v.callee v.ctr.callee v.ctr.suffix) s₀ fun s' =>
      ((∀ r ∈ preserved, s'.gpr r = s₀.gpr r) ∧ s'.sp = s₀.sp) ∧
      match Spec.Siv.decryptWith (Spec.Siv.ctxMac s₀.mem C R) (Spec.Siv.ctxCiph s₀.mem C R)
          (Spec.Siv.components 64 s₀.mem A N) (Spec.Aes.bytesAt s₀.mem T 16) (Spec.Aes.bytesAt s₀.mem P L) with
      | some pt => (s'.gpr .x0).setWidth 32 = 1 ∧ Spec.Aes.bytesAt s'.mem P L = pt
      | none => (s'.gpr .x0).setWidth 32 = 0 ∧ Spec.Aes.bytesAt s'.mem P L = Spec.Siv.zeros L := by
  have e := h.env
  obtain hRb : 16 * (R + 1) ≤ 240 := by rcases e.rounds with h | h | h <;> omega_arith
  obtain ⟨dC, dP, -⟩ := h.sdone_dis
  obtain wC : ∀ r ∈ [(⟨W, 16⟩ : Region)], (⟨C, 512⟩ : Region).Disjoint r := fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact e.c_w.sub_right (Region.sub_prefix (by have := sivOffs; omega))
  refine WP.seq (WP.mono (encS2v_wp v hv h) fun s hs => WP.seq (WP.mono (sivIn_wp h hT hs)
    fun s₁ ⟨sp₁, sv₁, f₁, v₁⟩ => WP.mono (openTail_wp v hv e h.cp h.pw sp₁ sv₁)
    fun s' ⟨g', sp', _, out'⟩ => ⟨⟨g', sp'⟩, ?_⟩))
  rw [ctxMac_frame f₁ wC hRb, ctxCiph_frame f₁ wC hRb,
    Proof.Cmac.bytesAt_frame (p := P) f₁ (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact e.p_w.sub_right (Region.sub_prefix (len := 16) (by have := sivOffs; omega))) (by have := e.lt; omega_arith),
    Proof.Cmac.bytesAt_frame (p := D) f₁ (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (by have := e.dS (d := 0) (n := 16) (by have := sivOffs; omega) (by omega); rwa [k0] at this)) (by decide), v₁,
    ctxMac_frame hs.frame dC hRb, ctxCiph_frame hs.frame dC hRb,
    Proof.Cmac.bytesAt_frame hs.frame dP (by have := e.lt; omega_arith), hs.acc] at out'
  rw [Spec.Siv.decryptWith_eq]
  exact out'

end VG.Proof.AesSiv.AArch64

end

/-!
# AES-SIV on AArch64: CTR is constant time

`ctrWhole`'s call of `vg_aes_ctr32` takes the pointers and `k`, which the
length of the data, public (`x23`), decides, so the code around it passes
the taint analysis and its arguments are the same in both runs (`ctr_rel` of
`AesGcm.AArch64`). After it, every block's pointer and length are public
(`x22`, `x23`), so the code around the call of `vg_aes_ctr32` passes the
taint analysis, and the call's arguments are the same in both runs
(`ctr_rel` of `CmacAes.AArch64`). Both runs leave the loop after the same
block, the last one (`ctr_tail`).
-/

@[expose] public section

namespace VG.Proof.AesSiv.AArch64

open VG VG.AArch64 VG.AArch64.RegUpd VG.Impl.AesSiv.AArch64
open VG.Impl.CmacAes.AArch64 (mov)
open VG.Proof.CmacAes.AArch64 (CallPre ctr_callLe ctr_relLe agree_of k0)
open VG.Proof.CmacAes.Stream.AArch64 (copyMem_frame eval_zero)
open VG.Proof.AesGcm.AArch64 (CtrCall)

variable {Nw : Nat} {s₀ : State} {C D P W : Addr} {R L : Nat}

theorem cr_agree {s₀' a b : State} {i : Nat} (hq : s₀.sp = s₀'.sp) (ha : CR s₀ C D P W R L i a)
    (hb : CR s₀' C D P W R L i b) :
    taint.Agree (Taint.ofRegs [.x19, .x20, .x21, .x22, .x23]) a b := by
  refine agree_of (by rw [ha.sp, hb.sp, hq]) fun r hr => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · rw [ha.x19, hb.x19]
  · rw [ha.x20, hb.x20]
  · rw [ha.x21, hb.x21]
  · rw [ha.x22, hb.x22]
  · rw [ha.x23, hb.x23]

theorem ctrPre_wp (h : Env Nw s₀ C D P W R L) {i : Nat} {s : State} (hr : CR s₀ C D P W R L i s) :
    WP isa (.block ctrPre) s fun t => CallPre t (C + BitVec.ofNat 64 272) (W + BitVec.ofNat 64 96)
      (W + BitVec.ofNat 64 80) (W + BitVec.ofNat 64 272) R Nw ∧ CR s₀ C D P W R L i t := by
  have hwW := h.wW
  obtain ⟨s₁, run₁, x0₁, x1₁, x2₁, x3₁, x4₁, x5₁, g₁, m₁, sp₁, rd₁, wr₁⟩ :=
    ctrPre_ok h hr.x19 hr.x20 hr.x21 hr.rd hr.wr
  have hz : Spec.Aes.bytesAt s₁.mem (W + BitVec.ofNat 64 80) 16 = Spec.Cmac.zeros 16 := by
    rw [m₁, Proof.Cmac.bytesAt_frame (copyMem_frame _ _ _) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact Offset.disjoint W (by omega_using []) (by omega_using []) (by omega_using []))
      (by decide), Proof.Cmac.zero2_bytes]
  have hr₁ := hr.keep (fun r hr _ => g₁ r hr) sp₁ rd₁ wr₁
  exact WP.of_runBlock ⟨s₁, run₁, h.cargs hr₁.rd hr₁.wr x0₁ x1₁ x2₁ x3₁ x4₁ x5₁ hz, hr₁⟩

/-- A block is constant time. -/
theorem body_rel (v : Proof.Aes.AArch64.Ctr32Impl) (hv : v.scratch ≤ Nw) {s₀' : State} (h : Env Nw s₀ C D P W R L)
    (h' : Env Nw s₀' C D P W R L) (hq : s₀.sp = s₀'.sp) (i : Nat) :
    RelCT isa (fun a b => CR s₀ C D P W R L i a ∧ CR s₀' C D P W R L i b) (ctrBody v.callee)
      fun _ _ => True := by
  obtain ⟨_, hA⟩ : ∃ hc, (taint.check (Taint.ofRegs [.x19, .x20, .x21, .x22, .x23]) (.block ctrPre)
      hc).isSome = true := ⟨_, by taint_decide⟩
  obtain ⟨_, hB⟩ : ∃ hc, (taint.check (Taint.ofRegs [.x19, .x20, .x21, .x22, .x23])
      (.seq ctrMin (.seq xorBytes (.seq (.block ctrPost) ctrLeft))) hc).isSome = true := ⟨_, by taint_decide⟩
  have r₁ := (RelCT.taint (A := taint) (P := fun a b => CR s₀ C D P W R L i a ∧ CR s₀' C D P W R L i b) _
    (fun a b hab => cr_agree hq hab.1 hab.2) hA).wp
    (F₁ := fun (t : State) => CallPre t (C + BitVec.ofNat 64 272) (W + BitVec.ofNat 64 96)
      (W + BitVec.ofNat 64 80) (W + BitVec.ofNat 64 272) R Nw ∧ CR s₀ C D P W R L i t)
    (F₂ := fun (t : State) => CallPre t (C + BitVec.ofNat 64 272) (W + BitVec.ofNat 64 96)
      (W + BitVec.ofNat 64 80) (W + BitVec.ofNat 64 272) R Nw ∧ CR s₀' C D P W R L i t)
    fun a b hab => ⟨ctrPre_wp h hab.1, ctrPre_wp h' hab.2⟩
  have r₂ := (ctr_relLe v hv (P := fun (a b : State) => (CallPre a (C + BitVec.ofNat 64 272) (W + BitVec.ofNat 64 96)
      (W + BitVec.ofNat 64 80) (W + BitVec.ofNat 64 272) R Nw ∧ CR s₀ C D P W R L i a) ∧
      CallPre b (C + BitVec.ofNat 64 272) (W + BitVec.ofNat 64 96)
      (W + BitVec.ofNat 64 80) (W + BitVec.ofNat 64 272) R Nw ∧ CR s₀' C D P W R L i b)
    fun a b hab => ⟨hab.1.1, hab.2.1, by rw [hab.1.2.sp, hab.2.2.sp, hq]⟩).wp
    (F₁ := CR s₀ C D P W R L i) (F₂ := CR s₀' C D P W R L i)
    fun a b hab => ⟨WP.mono (ctr_callLe v hv hab.1.1) fun _ p => hab.1.2.keep p.saved p.sp p.rd p.wr,
      WP.mono (ctr_callLe v hv hab.2.1) fun _ p => hab.2.2.keep p.saved p.sp p.rd p.wr⟩
  have r₃ := RelCT.taint (A := taint) (P := fun a b => CR s₀ C D P W R L i a ∧ CR s₀' C D P W R L i b) _
    (fun a b hab => cr_agree hq hab.1 hab.2) hB
  exact (r₁.mono (fun _ _ h => h) fun _ _ h => h.2).seq ((r₂.mono (fun _ _ h => h) fun _ _ h => h.2).seq r₃)

/-- Block `i` of a run. -/
def CI (Nw : Nat) (s₀ : State) (C D P W : Addr) (R L i : Nat) (s : State) : Prop :=
  ∃ m₀ q x, CInv Nw s₀ C D P W R L m₀ q x i s

/-- After the last block: the registers. -/
structure CE (s₀ : State) (C D P W : Addr) (R L : Nat) (s : State) : Prop where
  x19 : s.gpr .x19 = W
  x20 : s.gpr .x20 = C
  x21 : s.gpr .x21 = BitVec.ofNat 64 R
  x26 : s.gpr .x26 = P
  x27 : s.gpr .x27 = BitVec.ofNat 64 L
  sp : s.sp = s₀.sp
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr

/-- What a block leaves, for the loop: the last block, or the next one. -/
def BPost (Nw : Nat) (s₀ : State) (C D P W : Addr) (R L i : Nat) (s : State) : Prop :=
  (L - 16 * i ≤ 16 ∧ s.gpr .x23 = 0 ∧ CE s₀ C D P W R L s) ∨
    (16 < L - 16 * i ∧ s.gpr .x23 ≠ 0 ∧ CI Nw s₀ C D P W R L (i + 1) s)

theorem body_wp (v : Proof.Aes.AArch64.Ctr32Impl) (hv : v.scratch ≤ Nw) (h : Env Nw s₀ C D P W R L)
    (hcp : (⟨C, 512⟩ : Region).Disjoint ⟨P, L⟩) (hPw : (⟨P, L⟩ : Region) ∈ s₀.wr) {i : Nat} {s : State}
    (hs : CI Nw s₀ C D P W R L i s) :
    WP isa (ctrBody v.callee) s (BPost Nw s₀ C D P W R L i) := by
  obtain ⟨m₀, q, x, hi⟩ := hs
  refine ctr_head v hv h hcp hi fun t₃ hh => WP.mono (ctr_tail h hPw hi hh) fun t ht => ?_
  rcases ht with ⟨hc, hz, hd⟩ | ⟨hc, hz, hi'⟩
  · exact Or.inl ⟨hc, hz, hd.x19, hd.x20, hd.x21, hd.x26, hd.x27, hd.sp, hd.rd, hd.wr⟩
  · exact Or.inr ⟨hc, hz, m₀, q, x, hi'⟩

theorem CI.cr {i : Nat} {s : State} (hs : CI Nw s₀ C D P W R L i s) : CR s₀ C D P W R L i s :=
  let ⟨_, _, _, hi⟩ := hs; hi.cr

theorem eval_x23 (s : State) : isa.eval (.nonzero .x .x23) s = some (s.gpr .x23 != 0) := by
  show some (s.read .x .x23 != 0) = _
  rw [State.read, BitVec.setWidth_eq]

theorem loop_rel (v : Proof.Aes.AArch64.Ctr32Impl) (hv : v.scratch ≤ Nw) {s₀' : State} (h : Env Nw s₀ C D P W R L)
    (h' : Env Nw s₀' C D P W R L) (hq : s₀.sp = s₀'.sp) (hcp : (⟨C, 512⟩ : Region).Disjoint ⟨P, L⟩)
    (hPw : (⟨P, L⟩ : Region) ∈ s₀.wr) (hPw' : (⟨P, L⟩ : Region) ∈ s₀'.wr) (n : Nat) :
    RelCT isa (fun a b => ∃ i, n = L - 16 * i ∧ CI Nw s₀ C D P W R L i a ∧ CI Nw s₀' C D P W R L i b)
      (.loop (ctrBody v.callee) (.nonzero .x .x23)) fun a b => CE s₀ C D P W R L a ∧ CE s₀' C D P W R L b := by
  refine RelCT.loop (M := isa) (fun (k : Nat) (a b : State) => ∃ i, k = L - 16 * i ∧ CI Nw s₀ C D P W R L i a ∧
    CI Nw s₀' C D P W R L i b) (fun k => ?_) n
  refine RelCT.exists_ fun i => ?_
  by_cases hk : k = L - 16 * i
  swap
  · exact RelCT.of_false fun a b hab => hk hab.1
  refine (((body_rel v hv h h' hq i).mono (fun a b hab => ⟨hab.2.1.cr, hab.2.2.cr⟩) fun _ _ h => h).wp
    (F₁ := BPost Nw s₀ C D P W R L i) (F₂ := BPost Nw s₀' C D P W R L i)
    fun a b hab => ⟨body_wp v hv h hcp hPw hab.2.1, body_wp v hv h' hcp hPw' hab.2.2⟩).mono
    (fun _ _ h => h) fun a b ⟨_, ha, hb⟩ => ?_
  rw [eval_x23, eval_x23]
  rcases ha with ⟨hc, hz, he⟩ | ⟨hc, hz, hci⟩ <;> rcases hb with ⟨hc', hz', he'⟩ | ⟨hc', hz', hci'⟩
  · exact ⟨by rw [hz, hz'], fun _ => ⟨he, he'⟩, fun e => by simp [hz] at e⟩
  · omega
  · omega
  · exact ⟨by rw [hci.cr.x23, hci'.cr.x23], fun e => (hz (by simpa using e)).elim, fun _ =>
      ⟨L - 16 * (i + 1), by have := hci.cr; omega_using [hk, hc], i + 1, rfl, hci, hci'⟩⟩

/-- What `ctr` needs of a run: the registers, the data in `x26` and `x27`,
and a counter `Q` (whose last 32 bits are below `2³¹`). -/
structure CtrPre (s₀ : State) (C D P W : Addr) (R L : Nat) (s : State) : Prop where
  regs : Regs s₀ C D P W R L s
  x26 : s.gpr .x26 = P
  x27 : s.gpr .x27 = BitVec.ofNat 64 L
  cnt : ∃ (hi lo : BitVec 64) (q : List Byte), s.mem.readW (W + BitVec.ofNat 64 cntOff) 64 = rev64 hi ∧
    s.mem.readW (W + BitVec.ofNat 64 (cntOff + 8)) 64 = rev64 lo ∧ (hi ++ lo : BitVec 128) = Spec.Gcm.ofBytes q ∧
    q.length = 16 ∧ Spec.Siv.beNat q % 2 ^ 32 < 2 ^ 31

/-! ## The whole blocks -/

/-- `wholePre` leaves the arguments of `vg_aes_ctr32` and the registers. -/
theorem wholePre_wp (h : Env Nw s₀ C D P W R L) (hcp : (⟨C, 512⟩ : Region).Disjoint ⟨P, L⟩)
    (hPw : (⟨P, L⟩ : Region) ∈ s₀.wr) {s : State} (hr : Regs s₀ C D P W R L s) :
    WP isa (.block wholePre) s fun t => CtrCall t (C + BitVec.ofNat 64 272) (W + BitVec.ofNat 64 96) P
      (W + BitVec.ofNat 64 272) R (wholeOf L) Nw ∧ Regs s₀ C D P W R L t := by
  obtain ⟨s₁, run₁, x0₁, x1₁, x2₁, x3₁, x4₁, x5₁, g₁, _, sp₁, rd₁, wr₁⟩ := wholePre_ok h hr
  have hr₁ := hr.keep (fun r hr' _ => g₁ r hr') sp₁ rd₁ wr₁
  exact WP.of_runBlock ⟨s₁, run₁, wargs h hcp hPw hr₁.rd hr₁.wr (wholeOf_le L) x0₁ x1₁ x2₁ x3₁ x4₁ x5₁, hr₁⟩

/-- `ctrWhole` is constant time: the arguments of its call, `k` blocks
among them, depend only on the registers that hold the arguments. -/
theorem whole_rel (v : Proof.Aes.AArch64.Ctr32Impl) (hv : v.scratch ≤ Nw) {s₀' : State} (h : Env Nw s₀ C D P W R L)
    (h' : Env Nw s₀' C D P W R L) (hq : s₀.sp = s₀'.sp) (hcp : (⟨C, 512⟩ : Region).Disjoint ⟨P, L⟩)
    (hPw : (⟨P, L⟩ : Region) ∈ s₀.wr) (hPw' : (⟨P, L⟩ : Region) ∈ s₀'.wr) :
    RelCT isa (fun a b => Regs s₀ C D P W R L a ∧ Regs s₀' C D P W R L b) (ctrWhole v.callee)
      fun _ _ => True := by
  obtain ⟨_, hA⟩ : ∃ hc, (taint.check (Taint.ofRegs [.x19, .x20, .x21, .x22, .x23]) (.block wholePre)
      hc).isSome = true := ⟨_, by taint_decide⟩
  obtain ⟨_, hB⟩ : ∃ hc, (taint.check (Taint.ofRegs [.x19, .x20, .x21, .x22, .x23]) (.block wholePost)
      hc).isSome = true := ⟨_, by taint_decide⟩
  have r₁ := (RelCT.taint (A := taint) (P := fun a b => Regs s₀ C D P W R L a ∧ Regs s₀' C D P W R L b) _
    (fun a b hab => regs_agree hq hab.1 hab.2) hA).wp
    (F₁ := fun (t : State) => CtrCall t (C + BitVec.ofNat 64 272) (W + BitVec.ofNat 64 96) P
      (W + BitVec.ofNat 64 272) R (wholeOf L) Nw ∧ Regs s₀ C D P W R L t)
    (F₂ := fun (t : State) => CtrCall t (C + BitVec.ofNat 64 272) (W + BitVec.ofNat 64 96) P
      (W + BitVec.ofNat 64 272) R (wholeOf L) Nw ∧ Regs s₀' C D P W R L t)
    fun a b hab => ⟨wholePre_wp h hcp hPw hab.1, wholePre_wp h' hcp hPw' hab.2⟩
  have r₂ := (Proof.AesGcm.AArch64.ctr_relLe v hv (P := fun (a b : State) =>
      (CtrCall a (C + BitVec.ofNat 64 272) (W + BitVec.ofNat 64 96) P (W + BitVec.ofNat 64 272) R (wholeOf L) Nw ∧
        Regs s₀ C D P W R L a) ∧
      CtrCall b (C + BitVec.ofNat 64 272) (W + BitVec.ofNat 64 96) P (W + BitVec.ofNat 64 272) R (wholeOf L) Nw ∧
        Regs s₀' C D P W R L b)
    fun a b hab => ⟨_, _, _, _, _, _, hab.1.1, hab.2.1, by rw [hab.1.2.sp, hab.2.2.sp, hq]⟩).wp
    (F₁ := Regs s₀ C D P W R L) (F₂ := Regs s₀' C D P W R L)
    fun a b hab => ⟨WP.mono (Proof.AesGcm.AArch64.ctr_callLe v hv hab.1.1) fun _ p => hab.1.2.keep p.saved p.sp p.rd p.wr,
      WP.mono (Proof.AesGcm.AArch64.ctr_callLe v hv hab.2.1) fun _ p => hab.2.2.keep p.saved p.sp p.rd p.wr⟩
  have r₃ := RelCT.taint (A := taint) (P := fun a b => Regs s₀ C D P W R L a ∧ Regs s₀' C D P W R L b) _
    (fun a b hab => regs_agree hq hab.1 hab.2) hB
  exact (r₁.mono (fun _ _ h => h) fun _ _ h => h.2).seq ((r₂.mono (fun _ _ h => h) fun _ _ h => h.2).seq r₃)

/-- After `ctrWhole`: block `wholeOf L` of the rest of a run. -/
def WI (Nw : Nat) (s₀ : State) (C D P W : Addr) (R L : Nat) (s : State) : Prop :=
  ∃ m₀ q x, WInv Nw s₀ C D P W R L m₀ q x s

theorem whole_wp (v : Proof.Aes.AArch64.Ctr32Impl) (hv : v.scratch ≤ Nw) (h : Env Nw s₀ C D P W R L)
    (hcp : (⟨C, 512⟩ : Region).Disjoint ⟨P, L⟩) (hPw : (⟨P, L⟩ : Region) ∈ s₀.wr) {s : State}
    (hs : CtrPre s₀ C D P W R L s) :
    WP isa (ctrWhole v.callee) s (WI Nw s₀ C D P W R L) := by
  obtain ⟨hi, lo, q, hhi, hlo, hq, hql, hlow⟩ := hs.cnt
  exact WP.mono (ctrWhole_wp v hv h hcp hPw hs.regs hs.x26 hs.x27 hql hlow ⟨hi, lo, hhi, hlo, hq⟩) fun _ hw =>
    ⟨_, _, _, hw⟩

theorem WI.cr {s : State} (hs : WI Nw s₀ C D P W R L s) : CR s₀ C D P W R L (wholeOf L) s :=
  let ⟨_, _, _, hw⟩ := hs; hw.cr

theorem WI.ce {s : State} (hs : WI Nw s₀ C D P W R L s) : CE s₀ C D P W R L s :=
  ⟨hs.cr.x19, hs.cr.x20, hs.cr.x21, hs.cr.x26, hs.cr.x27, hs.cr.sp, hs.cr.rd, hs.cr.wr⟩

theorem WI.ci {s : State} (hs : WI Nw s₀ C D P W R L s) (hL : 16 * wholeOf L < L) :
    CI Nw s₀ C D P W R L (wholeOf L) s :=
  let ⟨m₀, q, x, hw⟩ := hs; ⟨m₀, q, x, hw.cinv hL⟩

theorem ctr_rel' (v : Proof.Aes.AArch64.Ctr32Impl) (hv : v.scratch ≤ Nw) {s₀' : State} (h : Env Nw s₀ C D P W R L)
    (h' : Env Nw s₀' C D P W R L) (hq : s₀.sp = s₀'.sp) (hcp : (⟨C, 512⟩ : Region).Disjoint ⟨P, L⟩)
    (hPw : (⟨P, L⟩ : Region) ∈ s₀.wr) (hPw' : (⟨P, L⟩ : Region) ∈ s₀'.wr) :
    RelCT isa (fun a b => CtrPre s₀ C D P W R L a ∧ CtrPre s₀' C D P W R L b) (ctr v.callee)
      fun a b => (Regs s₀ C D P W R L a ∧ a.gpr .x26 = P ∧ a.gpr .x27 = BitVec.ofNat 64 L) ∧
        Regs s₀' C D P W R L b ∧ b.gpr .x26 = P ∧ b.gpr .x27 = BitVec.ofNat 64 L := by
  have hlt := h.lt
  have hk := wholeOf_le L
  obtain ⟨_, hB⟩ : ∃ hc, (taint.check (Taint.ofRegs [.x26, .x27])
      (.block [mov .x22 .x26, mov .x23 .x27]) hc).isSome = true := ⟨_, by taint_decide⟩
  have w := ((whole_rel v hv h h' hq hcp hPw hPw').mono (P' := fun a b => CtrPre s₀ C D P W R L a ∧
      CtrPre s₀' C D P W R L b) (fun _ _ p => ⟨p.1.regs, p.2.regs⟩) fun _ _ p => p).wp
    (F₁ := WI Nw s₀ C D P W R L) (F₂ := WI Nw s₀' C D P W R L) fun a b hab =>
      ⟨whole_wp v hv h hcp hPw hab.1, whole_wp v hv h' hcp hPw' hab.2⟩
  have ev {σ s : State} (hs : WI Nw σ C D P W R L s) :
      isa.eval (.zero .x .x23) s = some (decide (L - 16 * wholeOf L = 0)) :=
    eval_zero (by omega_using [hlt]) hs.cr.x23
  have i := RelCT.ite (M := isa) (c := .zero .x .x23)
    (P := fun a b => WI Nw s₀ C D P W R L a ∧ WI Nw s₀' C D P W R L b)
    (Q := fun a b => CE s₀ C D P W R L a ∧ CE s₀' C D P W R L b)
    (fun a b hab => by rw [ev hab.1, ev hab.2])
    (RelCT.block_nil fun a b hab => ⟨hab.1.1.ce, hab.1.2.ce⟩)
    ((loop_rel v hv h h' hq hcp hPw hPw' (L - 16 * wholeOf L)).mono (fun a b hab => by
      have hL : 16 * wholeOf L < L := by
        have e := hab.2; rw [ev hab.1.1] at e
        simp at e; omega_using [e]
      exact ⟨wholeOf L, rfl, hab.1.1.ci hL, hab.1.2.ci hL⟩) fun _ _ h => h)
  have we {σ s : State} (hs : CE σ C D P W R L s) :
      WP isa (.block [mov .x22 .x26, mov .x23 .x27]) s fun t =>
        Regs σ C D P W R L t ∧ t.gpr .x26 = P ∧ t.gpr .x27 = BitVec.ofNat 64 L := by
    have hd := hs
    obtain ⟨t, run, x22, x23, g, sp, _, rd, wr⟩ := ctrEnd_ok hd.x26 hd.x27
    exact WP.of_runBlock ⟨t, run, ⟨by rw [g _ (by decide) (by decide), hd.x19], by rw [g _ (by decide) (by decide),
      hd.x20], by rw [g _ (by decide) (by decide), hd.x21], x22, x23, by rw [sp, hd.sp], by rw [rd, hd.rd],
      by rw [wr, hd.wr]⟩, by rw [g _ (by decide) (by decide), hd.x26], by rw [g _ (by decide) (by decide), hd.x27]⟩
  have e := (RelCT.taint (A := taint) (P := fun a b => CE s₀ C D P W R L a ∧ CE s₀' C D P W R L b) _
    (fun a b hab => by
      refine agree_of (by rw [hab.1.sp, hab.2.sp, hq]) fun r hr => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [hab.1.x26, hab.2.x26]
      · rw [hab.1.x27, hab.2.x27]) hB).wp
    (F₁ := fun (t : State) => Regs s₀ C D P W R L t ∧ t.gpr .x26 = P ∧ t.gpr .x27 = BitVec.ofNat 64 L)
    (F₂ := fun (t : State) => Regs s₀' C D P W R L t ∧ t.gpr .x26 = P ∧ t.gpr .x27 = BitVec.ofNat 64 L)
    fun a b hab => ⟨we hab.1, we hab.2⟩
  exact (w.mono (fun _ _ h => h) fun _ _ h => h.2).seq (i.seq (e.mono (fun _ _ h => h) fun _ _ h => h.2))

end VG.Proof.AesSiv.AArch64

end

/-!
# AES-SIV on AArch64: `encrypt` and `decrypt` are constant time

Two runs with the same public arguments and the same descriptors (`EPub`)
leak the same trace. The taint analysis proves the straight-line pieces from
the registers that are public, with what correctness says about the values
they load: in each iteration the component's address and length from the
descriptor (`adNext_wp`), the same in both runs since the descriptors are.
The calls are related by their callees' contracts (`fin_rel`, `cmacOf_rel`,
`finish_rel`, `ctr_rel'`).
-/

@[expose] public section

namespace VG.Proof.AesSiv.AArch64

open VG VG.AArch64 VG.AArch64.RegUpd VG.Impl.AesSiv.AArch64
open VG.Impl.CmacAes.AArch64 (mov)
open VG.Proof.CmacAes.AArch64 (agree_of)
open VG.Proof.CmacAes.Stream.AArch64 (FArgs fin_relLe eval_zero eval_nonzero)

variable {Nw : Nat} {s₀ s₀' : State} {C A P W D : Addr} {R N L : Nat}

/-- What two runs agree on besides the arguments `EPre` names: the stack
pointer and the descriptors. -/
structure EPub (s₀ s₀' : State) (A : Addr) (N : Nat) : Prop where
  sp : s₀.sp = s₀'.sp
  desc : ∀ j < N * 16, s₀.mem (A + BitVec.ofNat 64 j) = s₀'.mem (A + BitVec.ofNat 64 j)

/-- The same descriptors list the same components. -/
theorem EPub.comp_eq (hq : EPub s₀ s₀' A N) {i : Nat} (hi : i < N) : comp s₀.mem A i = comp s₀'.mem A i := by
  have r {d : Nat} (hd : d + 8 ≤ N * 16) : s₀.mem.readW (A + BitVec.ofNat 64 d) 64 =
      s₀'.mem.readW (A + BitVec.ofNat 64 d) 64 := by
    have e := Mem.read_congr (m := s₀.mem) (m' := s₀'.mem) (a := A + BitVec.ofNat 64 d) (n := 64 / 8)
      fun j hj => by rw [Offset.add_add]; exact hq.desc (d + j) (by omega_using [hd, hj])
    simp only [Mem.readW, e]
  unfold comp
  rw [r (d := 16 * i) (by omega_using [hi]), r (d := 16 * i + 8) (by omega_using [hi])]

/-- The save and S2V's first state. -/
theorem start_rel (v : Proof.CmacAes.AArch64.UpdateImpl) (hv : NwOk v Nw) (h : EPre Nw s₀ C A P W D R N L)
    (h' : EPre Nw s₀' C A P W D R N L) (hq : s₀.sp = s₀'.sp) :
    RelCT isa (fun a b => a = s₀ ∧ b = s₀')
      (.seq (.block (encPre ++ startPre)) (callFinalize v.ctr.callee v.ctr.suffix))
      fun a b => AInv Nw s₀ C A P W D R N L 0 a ∧ AInv Nw s₀' C A P W D R N L 0 b := by
  obtain ⟨_, hA⟩ : ∃ hc, (taint.check (Taint.ofRegs [.x0, .x1, .x2, .x3, .x4, .x5, .x7])
      (.block (encPre ++ startPre)) hc).isSome = true := ⟨_, by taint_decide⟩
  have a := (RelCT.taint (A := taint) (P := fun a b => a = s₀ ∧ b = s₀') _ (fun a b hab => by
    obtain ⟨rfl, rfl⟩ := hab
    refine agree_of hq fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [h.x0, h'.x0]
    · rw [h.x1, h'.x1]
    · rw [h.x2, h'.x2]
    · rw [h.x3, h'.x3]
    · rw [h.x4, h'.x4]
    · rw [h.x5, h'.x5]
    · rw [h.x7, h'.x7]) hA).wp
    (F₁ := Started s₀ C A P W D R N L) (F₂ := Started s₀' C A P W D R N L)
    fun a b hab => by obtain ⟨rfl, rfl⟩ := hab; exact ⟨start_ok h, start_ok h'⟩
  have f := (fin_relLe v.ctr ("vg_cmac_aes_finalize" ++ v.ctr.suffix) hv.fin
    (P := fun a b => Started s₀ C A P W D R N L a ∧ Started s₀' C A P W D R N L b)
    fun a b hab => ⟨hab.1.fargs h, hab.2.fargs h', by rw [hab.1.sp, hab.2.sp, hq]⟩).wp
    (F₁ := AInv Nw s₀ C A P W D R N L 0) (F₂ := AInv Nw s₀' C A P W D R N L 0)
    fun a b hab => ⟨start_wp v hv h hab.1, start_wp v hv h' hab.2⟩
  exact (a.mono (fun _ _ p => p) fun _ _ p => p.2).seq (f.mono (fun _ _ p => p) fun _ _ p => p.2)

/-- The state before the components, in both runs. -/
abbrev AA (Nw : Nat) (s₀ s₀' : State) (C A P W D : Addr) (R N L i : Nat) (a b : State) : Prop :=
  AInv Nw s₀ C A P W D R N L i a ∧ AInv Nw s₀' C A P W D R N L i b

/-- The descriptor's pointer and the count left, as in the loop's state. -/
def XA (A : Addr) (N i : Nat) (s : State) : Prop :=
  s.gpr .x24 = A + BitVec.ofNat 64 (16 * i) ∧ s.gpr .x25 = BitVec.ofNat 64 (N - i)

/-- One component in both runs. -/
theorem adBody_rel (v : Proof.CmacAes.AArch64.UpdateImpl) (hv : NwOk v Nw) (h : EPre Nw s₀ C A P W D R N L)
    (h' : EPre Nw s₀' C A P W D R N L) (hq : EPub s₀ s₀' A N) {i : Nat} (hiN : i < N) :
    RelCT isa (AA Nw s₀ s₀' C A P W D R N L i)
      (.seq (.block adNext) (.seq (cmacOf v.callee v.ctr.callee v.ctr.suffix stOff) (.block adStep)))
      (AA Nw s₀ s₀' C A P W D R N L (i + 1)) := by
  have hQ := h.comps _ (comp_mem s₀.mem A hiN)
  have hQ' := h'.comps _ (comp_mem s₀'.mem A hiN)
  have ec := hq.comp_eq hiN
  rw [← ec] at hQ'
  obtain ⟨_, hA⟩ : ∃ hc, (taint.check (Taint.ofRegs [.x19, .x20, .x21, .x24, .x25])
      (.block adNext) hc).isSome = true := ⟨_, by taint_decide⟩
  obtain ⟨_, hC⟩ : ∃ hc, (taint.check (Taint.ofRegs [.x19, .x20, .x21, .x22, .x23, .x24, .x25])
      (.block adStep) hc).isSome = true := ⟨_, by taint_decide⟩
  have p₁ := (RelCT.taint (A := taint) (P := AA Nw s₀ s₀' C A P W D R N L i) _
    (fun a b hab => by
      refine agree_of (by rw [hab.1.sp, hab.2.sp, hq.sp]) fun r hr => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · rw [hab.1.x19, hab.2.x19]
      · rw [hab.1.x20, hab.2.x20]
      · rw [hab.1.x21, hab.2.x21]
      · rw [hab.1.x24, hab.2.x24]
      · rw [hab.1.x25, hab.2.x25]) hA).wp
    (F₁ := fun (s : State) => Regs s₀ C D (comp s₀.mem A i).base W R (comp s₀.mem A i).len s ∧ XA A N i s)
    (F₂ := fun (s : State) => Regs s₀' C D (comp s₀.mem A i).base W R (comp s₀.mem A i).len s ∧ XA A N i s)
    fun a b hab => ⟨WP.mono (adNext_wp h hiN hab.1) fun _ p =>
        ⟨p.1, by rw [p.2.1 _ (by decide) (by decide), hab.1.x24], by rw [p.2.1 _ (by decide) (by decide), hab.1.x25]⟩,
      WP.mono (adNext_wp h' hiN hab.2) fun _ p => ⟨by rw [ec]; exact p.1,
        by rw [p.2.1 _ (by decide) (by decide), hab.2.x24], by rw [p.2.1 _ (by decide) (by decide), hab.2.x25]⟩⟩
  have xa {σ s : State} (hσ : Env Nw σ C D (comp s₀.mem A i).base W R (comp s₀.mem A i).len)
      (hs : Regs σ C D (comp s₀.mem A i).base W R (comp s₀.mem A i).len s ∧ XA A N i s) :
      WP isa (cmacOf v.callee v.ctr.callee v.ctr.suffix stOff) s fun t =>
        Regs σ C D (comp s₀.mem A i).base W R (comp s₀.mem A i).len t ∧ XA A N i t :=
    WP.mono (cmacOf_wp v hv hσ hs.1) fun _ p =>
      ⟨p.regs, by rw [p.hold _ (by decide), hs.2.1], by rw [p.hold _ (by decide), hs.2.2]⟩
  have p₂ := ((cmacOf_rel v hv hQ hQ' hq.sp).mono
    (P' := fun a b => (Regs s₀ C D (comp s₀.mem A i).base W R (comp s₀.mem A i).len a ∧ XA A N i a) ∧
      Regs s₀' C D (comp s₀.mem A i).base W R (comp s₀.mem A i).len b ∧ XA A N i b)
    (fun _ _ p => ⟨p.1.1, p.2.1⟩) fun _ _ p => p).wp
    (F₁ := fun (s : State) => Regs s₀ C D (comp s₀.mem A i).base W R (comp s₀.mem A i).len s ∧ XA A N i s)
    (F₂ := fun (s : State) => Regs s₀' C D (comp s₀.mem A i).base W R (comp s₀.mem A i).len s ∧ XA A N i s)
    fun a b hab => ⟨xa hQ hab.1, xa hQ' hab.2⟩
  have p₃ := RelCT.taint (A := taint)
    (P := fun a b => (Regs s₀ C D (comp s₀.mem A i).base W R (comp s₀.mem A i).len a ∧ XA A N i a) ∧
      Regs s₀' C D (comp s₀.mem A i).base W R (comp s₀.mem A i).len b ∧ XA A N i b) _
    (fun a b hab => by
      have e := regs_agree' (rs := [.x24, .x25]) hq.sp hab.1.1 hab.2.1 fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · rw [hab.1.2.1, hab.2.2.1]
        · rw [hab.1.2.2, hab.2.2.2]
      exact e) hC
  have body := (p₁.mono (fun _ _ p => p) fun _ _ p => p.2).seq
    ((p₂.mono (fun _ _ p => p) fun _ _ p => p.2).seq p₃)
  exact (body.wp (F₁ := AInv Nw s₀ C A P W D R N L (i + 1)) (F₂ := AInv Nw s₀' C A P W D R N L (i + 1))
    fun a b hab => ⟨adBody_wp v hv h hiN hab.1, adBody_wp v hv h' hiN hab.2⟩).mono (fun _ _ p => p) fun _ _ p => p.2

/-- S2V over the components in both runs. -/
theorem ads_rel (v : Proof.CmacAes.AArch64.UpdateImpl) (hv : NwOk v Nw) (h : EPre Nw s₀ C A P W D R N L)
    (h' : EPre Nw s₀' C A P W D R N L) (hq : EPub s₀ s₀' A N) :
    RelCT isa (AA Nw s₀ s₀' C A P W D R N L 0) (s2vAds v.callee v.ctr.callee v.ctr.suffix)
      (AA Nw s₀ s₀' C A P W D R N L N) := by
  have hN := h.N_lt
  have ev {σ s : State} (hs : AInv Nw σ C A P W D R N L 0 s) : isa.eval (.zero .x .x25) s = some (decide (N = 0)) :=
    eval_zero hN (by rw [hs.x25, Nat.sub_zero])
  refine RelCT.ite (fun a b hab => by rw [ev hab.1, ev hab.2]) ?_ ?_
  · refine RelCT.block_nil fun a b hab => ?_
    have e := hab.2
    rw [ev hab.1.1] at e
    have hN0 : N = 0 := by simpa using e
    rw [hN0] at hab ⊢
    exact hab.1
  by_cases hN0 : N = 0
  · exact RelCT.of_false fun a b hab => by
      have e := hab.2; rw [ev hab.1.1] at e; simp [hN0] at e
  refine (RelCT.loop (M := isa) (c := .nonzero .x .x25)
    (fun (n : Nat) (a b : State) => ∃ i, n = N - i ∧ i < N ∧ AA Nw s₀ s₀' C A P W D R N L i a b) (fun n => ?_)
    (N - 0)).mono (fun a b hab => ⟨0, rfl, Nat.pos_of_ne_zero hN0, hab.1⟩) fun _ _ p => p
  refine RelCT.exists_ fun i => ?_
  by_cases hc : n = N - i ∧ i < N
  swap
  · exact RelCT.of_false fun _ _ p => hc ⟨p.1, p.2.1⟩
  obtain ⟨rfl, hiN⟩ := hc
  refine (adBody_rel v hv h h' hq hiN).mono (fun _ _ p => p.2.2) fun a b p => ?_
  have ea := eval_nonzero (s := a) (r := .x25) (x := N - (i + 1)) (by omega_using [hN]) p.1.x25
  have eb := eval_nonzero (s := b) (r := .x25) (x := N - (i + 1)) (by omega_using [hN]) p.2.x25
  refine ⟨by rw [ea, eb], fun e => ?_, fun e => ?_⟩
  · have he : i + 1 = N := by rw [ea] at e; simp at e; omega_using [hiN, e]
    subst he; exact p
  · have he : i + 1 ≠ N := by rw [ea] at e; simp at e; omega_using [e]
    exact ⟨N - (i + 1), by omega_using [hiN], i + 1, rfl, by omega_using [hiN, he], p⟩

/-- S2V of the associated data in both runs. -/
theorem encS2v_rel (v : Proof.CmacAes.AArch64.UpdateImpl) (hv : NwOk v Nw) (h : EPre Nw s₀ C A P W D R N L)
    (h' : EPre Nw s₀' C A P W D R N L) (hq : EPub s₀ s₀' A N) :
    RelCT isa (fun a b => a = s₀ ∧ b = s₀') (encS2v v.callee v.ctr.callee v.ctr.suffix)
      fun a b => SDone Nw s₀ C A P W D R N L a ∧ SDone Nw s₀' C A P W D R N L b := by
  obtain ⟨_, hE⟩ : ∃ hc, (taint.check (Taint.ofRegs [.x26, .x27])
      (.block [mov .x22 .x26, mov .x23 .x27]) hc).isSome = true := ⟨_, by taint_decide⟩
  have e := (RelCT.taint (A := taint) (P := AA Nw s₀ s₀' C A P W D R N L N) _
    (fun a b hab => by
      refine agree_of (by rw [hab.1.sp, hab.2.sp, hq.sp]) fun r hr => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [hab.1.x26, hab.2.x26]
      · rw [hab.1.x27, hab.2.x27]) hE).wp
    (F₁ := SDone Nw s₀ C A P W D R N L) (F₂ := SDone Nw s₀' C A P W D R N L)
    fun a b hab => ⟨adsEnd_wp hab.1, adsEnd_wp hab.2⟩
  exact RelCT.assoc ((start_rel v hv h h' hq.sp).seq ((ads_rel v hv h h' hq).seq
    (e.mono (fun _ _ p => p) fun _ _ p => p.2)))

/-! ## The ends -/

theorem finish_spre (v : Proof.CmacAes.AArch64.UpdateImpl) (hv : NwOk v Nw) {σ : State} {C D P W : Addr} {R L : Nat}
    (h : Env Nw σ C D P W R L) {s : State} (hs : SPre σ C D P W R L s) {out : Nat} (hout : out = 0 ∨ out = 112) :
    WP isa (finish v.callee v.ctr.callee v.ctr.suffix out) s (SPre σ C D P W R L) :=
  WP.mono (finish_wp v hv h hs.regs hout) fun t ht =>
    ⟨ht.regs, by rw [ht.hold.1, hs.x26], by rw [ht.hold.2, hs.x27]⟩

theorem counter_ctrPre {σ : State} {C D P W : Addr} {R L : Nat} (h : Env Nw σ C D P W R L) {s : State}
    (hs : SPre σ C D P W R L s) : WP isa (.block (counter 0)) s (CtrPre σ C D P W R L) := by
  obtain ⟨s₁, run₁, m₁, g₁, sp₁, rd₁, wr₁⟩ := counter_ok h hs.regs.x19 hs.regs.rd hs.regs.wr
  obtain ⟨hi, lo, e₁, e₂, e₃⟩ := counter_cnt s.mem W
  refine WP.of_runBlock ⟨s₁, run₁, hs.regs.keep' (fun r hr => g₁ r (by rintro rfl; revert hr; decide)
    (by rintro rfl; revert hr; decide)) sp₁ rd₁ wr₁, by rw [g₁ _ (by decide) (by decide), hs.x26],
    by rw [g₁ _ (by decide) (by decide), hs.x27], ⟨hi, lo, _, by rw [m₁]; exact e₁, by rw [m₁]; exact e₂, e₃, length_counter _, counter_low _⟩⟩

/-- The registers of both runs, with the data in `x26` and `x27`. -/
abbrev RD (s₀ s₀' : State) (C D P W : Addr) (R L : Nat) (a b : State) : Prop :=
  (Regs s₀ C D P W R L a ∧ a.gpr .x26 = P ∧ a.gpr .x27 = BitVec.ofNat 64 L) ∧
    Regs s₀' C D P W R L b ∧ b.gpr .x26 = P ∧ b.gpr .x27 = BitVec.ofNat 64 L

theorem rd_agree {s₀ s₀' : State} {C D P W : Addr} {R L : Nat} (hq : s₀.sp = s₀'.sp) {a b : State}
    (hab : RD s₀ s₀' C D P W R L a b) :
    taint.Agree (Taint.ofRegs (([.x19, .x20, .x21, .x22, .x23] : List Reg) ++ ([.x26, .x27] : List Reg))) a b :=
  regs_agree' hq hab.1.1 hab.2.1 fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [hab.1.2.1, hab.2.2.1]
    · rw [hab.1.2.2, hab.2.2.2]

/-- The address of `siv`, `T`, in its slot of the working space. -/
abbrev Slot (W T : Addr) (s : State) : Prop := s.mem.readW (W + BitVec.ofNat 64 248) 64 = T

theorem finish_slot (v : Proof.CmacAes.AArch64.UpdateImpl) (hv : NwOk v Nw) {σ : State} {C D P W T : Addr} {R L : Nat}
    (h : Env Nw σ C D P W R L) {s : State} (hs : SPre σ C D P W R L s) (hl : Slot W T s) :
    WP isa (finish v.callee v.ctr.callee v.ctr.suffix 0) s fun t => SPre σ C D P W R L t ∧ Slot W T t :=
  WP.mono (finish_wp v hv h hs.regs (Or.inl rfl)) fun t ht =>
    ⟨⟨ht.regs, by rw [ht.hold.1, hs.x26], by rw [ht.hold.2, hs.x27]⟩, by
      rw [Slot, ht.frame.readW (Region.contains_self _ _)
        (fin_dis h (out := 0) (d := 248) (by decide) (by have := sivOffs; omega) (by decide) (by decide) (by decide)
          (by decide)) (by decide)]
      exact hl⟩

theorem counter_slot {σ : State} {C D P W T : Addr} {R L : Nat} (h : Env Nw σ C D P W R L) {s : State}
    (hs : SPre σ C D P W R L s) (hl : Slot W T s) :
    WP isa (.block (counter 0)) s fun t => CtrPre σ C D P W R L t ∧ Slot W T t := by
  obtain ⟨s₁, run₁, m₁, g₁, sp₁, rd₁, wr₁⟩ := counter_ok h hs.regs.x19 hs.regs.rd hs.regs.wr
  obtain ⟨hi, lo, e₁, e₂, e₃⟩ := counter_cnt s.mem W
  refine WP.of_runBlock ⟨s₁, run₁, ⟨hs.regs.keep' (fun r hr => g₁ r (by rintro rfl; revert hr; decide)
    (by rintro rfl; revert hr; decide)) sp₁ rd₁ wr₁, by rw [g₁ _ (by decide) (by decide), hs.x26],
    by rw [g₁ _ (by decide) (by decide), hs.x27], ⟨hi, lo, _, by rw [m₁]; exact e₁, by rw [m₁]; exact e₂, e₃, length_counter _, counter_low _⟩⟩, ?_⟩
  have f₁ : Frame (cntRegions W) s.mem s₁.mem := m₁ ▸ counter_frame _ _ _ _
  rw [Slot, f₁.readW (Region.contains_self _ _) (cnt_dis (d := 248) (by decide) (by decide)) (by decide)]
  exact hl

theorem ctr_slot (v : Proof.Aes.AArch64.Ctr32Impl) (hv : v.scratch ≤ Nw) {σ : State} {C D P W T : Addr} {R L : Nat}
    (h : Env Nw σ C D P W R L) (hcp : (⟨C, 512⟩ : Region).Disjoint ⟨P, L⟩) (hPw : (⟨P, L⟩ : Region) ∈ σ.wr)
    {s : State} (hs : CtrPre σ C D P W R L s) (hl : Slot W T s) :
    WP isa (ctr v.callee) s (Slot W T) := by
  obtain ⟨hi, lo, q, e₁, e₂, e₃, hql, hlow⟩ := hs.cnt
  refine WP.mono (ctr_wp v hv h hcp hPw hs.regs hql hlow ⟨hi, lo, e₁, e₂, e₃⟩ hs.x26 hs.x27) fun t ht => ?_
  rw [Slot, ht.frame.readW (Region.contains_self _ _) (ctr_dis h (d := 248) (by decide) (by decide))
    (by decide)]
  exact hl

/-- The copy of the IV to `siv`, in both runs: its addresses, `T` and `W`,
are the same. -/
theorem sivOut_rel {σ σ' : State} {C D P W T : Addr} {R L : Nat} (h : Env Nw σ C D P W R L)
    (h' : Env Nw σ' C D P W R L) (hq : σ.sp = σ'.sp) (hTw : (⟨T, 16⟩ : Region) ∈ σ.wr)
    (hTw' : (⟨T, 16⟩ : Region) ∈ σ'.wr) (wT : T.toNat + 16 ≤ 2 ^ 64) :
    RelCT isa (fun a b => (RD σ σ' C D P W R L a b ∧ Slot W T a) ∧ Slot W T b) (.block sivOut)
      fun a b => (a.gpr .x19 = W ∧ a.sp = σ.sp) ∧ b.gpr .x19 = W ∧ b.sp = σ'.sp := by
  obtain ⟨_, hA⟩ : ∃ hc, (taint.check (Taint.ofRegs [.x19]) (.block (sivOut.take 1)) hc).isSome = true :=
    ⟨_, by taint_decide⟩
  obtain ⟨_, hB⟩ : ∃ hc, (taint.check (Taint.ofRegs [.x9, .x19]) (.block (sivOut.drop 1)) hc).isSome = true :=
    ⟨_, by taint_decide⟩
  have run {σ : State} (e : Env Nw σ C D P W R L) (hTw : (⟨T, 16⟩ : Region) ∈ σ.wr) {s : State}
      (hr : Regs σ C D P W R L s) (hl : Slot W T s) :
      ∃ s', runBlock isa sivOut s = some s' ∧ s'.gpr .x19 = W ∧ s'.sp = σ.sp := by
    have inT (d : Nat) (hd : d + 8 ≤ 16) : InRegions s.wr (T + BitVec.ofNat 64 d) 8 := by
      rw [hr.wr]; exact ⟨_, hTw, Offset.contains_base T hd (by have := wT; omega_using [hd])⟩
    obtain ⟨s', run', -, g', sp', -, -⟩ := sivOut_ok hr.x19 hl (e.inRW hr.rd hr.wr (d := 248) (n := 8) (by have := sivOffs; omega))
      (e.inRW hr.rd hr.wr (d := 0) (n := 8) (by have := sivOffs; omega)) (e.inRW hr.rd hr.wr (d := 8) (n := 8) (by have := sivOffs; omega))
      (inT 0 (by decide)) (inT 8 (by decide))
    exact ⟨s', run', by rw [g' _ (by decide) (by decide), hr.x19], by rw [sp', hr.sp]⟩
  have head {σ : State} (e : Env Nw σ C D P W R L) {s : State} (hr : Regs σ C D P W R L s) (hl : Slot W T s) :
      WP isa (.block (sivOut.take 1)) s fun t => t.gpr .x9 = T ∧ t.gpr .x19 = W ∧ t.sp = σ.sp := by
    have r₂ := e.inRW hr.rd hr.wr (d := 248) (n := 8) (by have := sivOffs; omega)
    simp only [Slot, Mem.readW, BitVec.setWidth_eq] at hl
    exact WP.of_runBlock ⟨_, by
      simp only [↓reduceIte, Nat.reduceLT, Nat.reduceMod, Nat.reduceMul, and_self, sivOut, List.take,
        runBlock_cons, runStep_some, runBlock_nil, exec, addr, State.load, Size.bytes, Size.bits,
        Option.bind_some, Option.map_some, BitVec.setWidth_eq, hr.x19, r₂, hl]
      rfl, by simp [gpr_write], by simp [gpr_write, hr.x19], by rw [← hr.sp]; rfl⟩
  have a := (RelCT.taint (A := taint) (P := fun (a b : State) => (RD σ σ' C D P W R L a b ∧ Slot W T a) ∧ Slot W T b) _
    (fun a b hab => agree_of (by rw [hab.1.1.1.1.sp, hab.1.1.2.1.sp, hq]) fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [hab.1.1.1.1.x19, hab.1.1.2.1.x19]) hA).wp
    (F₁ := fun (t : State) => t.gpr .x9 = T ∧ t.gpr .x19 = W ∧ t.sp = σ.sp)
    (F₂ := fun (t : State) => t.gpr .x9 = T ∧ t.gpr .x19 = W ∧ t.sp = σ'.sp)
    fun a b hab => ⟨head h hab.1.1.1.1 hab.1.2, head h' hab.1.1.2.1 hab.2⟩
  have b := RelCT.taint (A := taint)
    (P := fun (a b : State) => (a.gpr .x9 = T ∧ a.gpr .x19 = W ∧ a.sp = σ.sp) ∧
      b.gpr .x9 = T ∧ b.gpr .x19 = W ∧ b.sp = σ'.sp) _
    (fun a b hab => agree_of (by rw [hab.1.2.2, hab.2.2.2, hq]) fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [hab.1.1, hab.2.1]
      · rw [hab.1.2.1, hab.2.2.1]) hB
  rw [show (Code.block sivOut : Prog isa) = .block (sivOut.take 1 ++ sivOut.drop 1) by
    rw [List.take_append_drop]]
  refine ((RelCT.block_append ((a.mono (fun _ _ p => p) fun _ _ p => p.2).seq b)).wp
    (F₁ := fun (t : State) => t.gpr .x19 = W ∧ t.sp = σ.sp)
    (F₂ := fun (t : State) => t.gpr .x19 = W ∧ t.sp = σ'.sp) fun a b hab => ?_).mono
    (fun _ _ p => p) fun _ _ p => p.2
  rw [List.take_append_drop]
  obtain ⟨a', ra, xa, sa⟩ := run h hTw hab.1.1.1.1 hab.1.2
  obtain ⟨b', rb, xb, sb⟩ := run h' hTw' hab.1.1.2.1 hab.2
  exact ⟨WP.of_runBlock ⟨a', ra, xa, sa⟩, WP.of_runBlock ⟨b', rb, xb, sb⟩⟩

theorem sealTail_rel (v : Proof.CmacAes.AArch64.UpdateImpl) (hv : NwOk v Nw) {σ σ' : State} {C D P W T : Addr} {R L : Nat}
    (h : Env Nw σ C D P W R L) (h' : Env Nw σ' C D P W R L) (hq : σ.sp = σ'.sp)
    (hcp : (⟨C, 512⟩ : Region).Disjoint ⟨P, L⟩) (hPw : (⟨P, L⟩ : Region) ∈ σ.wr)
    (hPw' : (⟨P, L⟩ : Region) ∈ σ'.wr) (hTw : (⟨T, 16⟩ : Region) ∈ σ.wr)
    (hTw' : (⟨T, 16⟩ : Region) ∈ σ'.wr) (wT : T.toNat + 16 ≤ 2 ^ 64) :
    RelCT isa (fun a b => (SPre σ C D P W R L a ∧ Slot W T a) ∧ SPre σ' C D P W R L b ∧ Slot W T b)
      (.seq (finish v.callee v.ctr.callee v.ctr.suffix 0)
        (.seq (.block (counter 0)) (.seq (ctr v.ctr.callee) (.seq (.block sivOut) (.block restore)))))
      fun _ _ => True := by
  obtain ⟨_, hB⟩ : ∃ hc, (taint.check (Taint.ofRegs [.x19, .x20, .x21, .x22, .x23])
      (.block (counter 0)) hc).isSome = true := ⟨_, by taint_decide⟩
  obtain ⟨_, hC⟩ : ∃ hc, (taint.check (Taint.ofRegs [.x19]) (.block restore) hc).isSome = true :=
    ⟨_, by taint_decide⟩
  have f := ((finish_rel v hv h h' hq (Or.inl rfl)).mono
      (P' := fun (a b : State) => (SPre σ C D P W R L a ∧ Slot W T a) ∧ SPre σ' C D P W R L b ∧ Slot W T b)
      (fun _ _ p => ⟨p.1.1.regs, p.2.1.regs⟩) fun _ _ p => p).wp
    (F₁ := fun (t : State) => SPre σ C D P W R L t ∧ Slot W T t)
    (F₂ := fun (t : State) => SPre σ' C D P W R L t ∧ Slot W T t)
    fun a b hab => ⟨finish_slot v hv h hab.1.1 hab.1.2, finish_slot v hv h' hab.2.1 hab.2.2⟩
  have c := (RelCT.taint (A := taint)
    (P := fun (a b : State) => (SPre σ C D P W R L a ∧ Slot W T a) ∧ SPre σ' C D P W R L b ∧ Slot W T b) _
    (fun a b hab => regs_agree hq hab.1.1.regs hab.2.1.regs) hB).wp
    (F₁ := fun (t : State) => CtrPre σ C D P W R L t ∧ Slot W T t)
    (F₂ := fun (t : State) => CtrPre σ' C D P W R L t ∧ Slot W T t)
    fun a b hab => ⟨counter_slot h hab.1.1 hab.1.2, counter_slot h' hab.2.1 hab.2.2⟩
  have k := ((ctr_rel' v.ctr hv.ctr h h' hq hcp hPw hPw').mono
      (P' := fun (a b : State) => (CtrPre σ C D P W R L a ∧ Slot W T a) ∧ CtrPre σ' C D P W R L b ∧ Slot W T b)
      (fun _ _ p => ⟨p.1.1, p.2.1⟩) fun _ _ p => p).wp
    (F₁ := Slot W T) (F₂ := Slot W T)
    fun a b hab => ⟨ctr_slot v.ctr hv.ctr h hcp hPw hab.1.1 hab.1.2, ctr_slot v.ctr hv.ctr h' hcp hPw' hab.2.1 hab.2.2⟩
  have r := RelCT.taint (A := taint)
    (P := fun (a b : State) => (a.gpr .x19 = W ∧ a.sp = σ.sp) ∧ b.gpr .x19 = W ∧ b.sp = σ'.sp) _
    (fun a b hab => agree_of (by rw [hab.1.2, hab.2.2, hq]) fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [hab.1.1, hab.2.1]) hC
  exact (f.mono (fun _ _ p => p) fun _ _ p => p.2).seq ((c.mono (fun _ _ p => p) fun _ _ p => p.2).seq
    ((k.mono (fun _ _ p => p) fun _ _ p => ⟨⟨p.1, p.2.1⟩, p.2.2⟩).seq ((sivOut_rel h h' hq hTw hTw' wT).seq r)))

/-- `decrypt`'s end, from the registers in both runs: it compares the IVs
and masks the data without a branch, so nothing it does depends on the
result. -/
theorem openTail_rel (v : Proof.CmacAes.AArch64.UpdateImpl) (hv : NwOk v Nw) {σ σ' : State} {C D P W : Addr} {R L : Nat}
    (h : Env Nw σ C D P W R L) (h' : Env Nw σ' C D P W R L) (hq : σ.sp = σ'.sp)
    (hcp : (⟨C, 512⟩ : Region).Disjoint ⟨P, L⟩) (hPw : (⟨P, L⟩ : Region) ∈ σ.wr)
    (hPw' : (⟨P, L⟩ : Region) ∈ σ'.wr) :
    RelCT isa (fun a b => SPre σ C D P W R L a ∧ SPre σ' C D P W R L b)
      (.seq (.block (counter 0)) (.seq (ctr v.ctr.callee) (.seq (finish v.callee v.ctr.callee v.ctr.suffix tOff)
        (.seq (.block Impl.AesSiv.AArch64.compare) (.seq maskData (.block restore))))))
      fun _ _ => True := by
  obtain ⟨_, hA⟩ : ∃ hc, (taint.check (Taint.ofRegs [.x19, .x20, .x21, .x22, .x23])
      (.block (counter 0)) hc).isSome = true := ⟨_, by taint_decide⟩
  obtain ⟨_, hB⟩ : ∃ hc, (taint.check (Taint.ofRegs (([.x19, .x20, .x21, .x22, .x23] : List Reg) ++ ([.x26, .x27] : List Reg)))
      (.seq (.block Impl.AesSiv.AArch64.compare) (.seq maskData (.block restore))) hc).isSome = true :=
    ⟨_, by taint_decide⟩
  have c := (RelCT.taint (A := taint) (P := fun a b => SPre σ C D P W R L a ∧ SPre σ' C D P W R L b) _
    (fun a b hab => regs_agree hq hab.1.regs hab.2.regs) hA).wp
    (F₁ := CtrPre σ C D P W R L) (F₂ := CtrPre σ' C D P W R L) fun a b hab =>
      ⟨counter_ctrPre h hab.1, counter_ctrPre h' hab.2⟩
  have f := ((finish_rel v hv h h' hq (Or.inr rfl)).mono (P' := RD σ σ' C D P W R L)
      (fun _ _ p => ⟨p.1.1, p.2.1⟩) fun _ _ p => p).wp
    (F₁ := SPre σ C D P W R L) (F₂ := SPre σ' C D P W R L) fun a b hab =>
      ⟨finish_spre v hv h ⟨hab.1.1, hab.1.2.1, hab.1.2.2⟩ (Or.inr rfl),
        finish_spre v hv h' ⟨hab.2.1, hab.2.2.1, hab.2.2.2⟩ (Or.inr rfl)⟩
  have t := RelCT.taint (A := taint) (P := fun a b => SPre σ C D P W R L a ∧ SPre σ' C D P W R L b)
    _
    (fun a b hab => rd_agree hq ⟨⟨hab.1.regs, hab.1.x26, hab.1.x27⟩, hab.2.regs, hab.2.x26, hab.2.x27⟩) hB
  exact (c.mono (fun _ _ p => p) fun _ _ p => p.2).seq ((ctr_rel' v.ctr hv.ctr h h' hq hcp hPw hPw').seq
    ((f.mono (fun _ _ p => p) fun _ _ p => p.2).seq t))

/-- The address of `siv` in its slot after S2V. -/
theorem SDone.slot {T : Addr} (hT : SivArg Nw s₀ P W D T L) {s : State} (hs : SDone Nw s₀ C A P W D R N L s) :
    Slot W T s := by
  show s.mem.readW (W + BitVec.ofNat 64 248) 64 = T
  rw [hs.saved (.x6, 248) (by decide), hT.x6]

theorem encrypt_rel (v : Proof.CmacAes.AArch64.UpdateImpl) (hv : NwOk v Nw) (h : EPre Nw s₀ C A P W D R N L)
    (h' : EPre Nw s₀' C A P W D R N L) {T : Addr} (hT : SivArg Nw s₀ P W D T L) (hT' : SivArg Nw s₀' P W D T L)
    (hTw : (⟨T, 16⟩ : Region) ∈ s₀.wr) (hTw' : (⟨T, 16⟩ : Region) ∈ s₀'.wr) (hq : EPub s₀ s₀' A N) :
    RelCT isa (fun a b => a = s₀ ∧ b = s₀') (encrypt v.callee v.ctr.callee v.ctr.suffix) fun _ _ => True :=
  (encS2v_rel v hv h h' hq).seq ((sealTail_rel v hv h.env h'.env hq.sp h.cp h.pw h'.pw hTw hTw' hT.wT).mono
    (fun _ _ p => ⟨⟨p.1.spre, p.1.slot hT⟩, p.2.spre, p.2.slot hT'⟩) fun _ _ p => p)

/-- The copy of the received IV to `W`, in both runs: its addresses, `T` and
`W`, are the same. -/
theorem sivIn_rel (h : EPre Nw s₀ C A P W D R N L) (h' : EPre Nw s₀' C A P W D R N L) {T : Addr}
    (hT : SivArg Nw s₀ P W D T L) (hT' : SivArg Nw s₀' P W D T L) (hq : s₀.sp = s₀'.sp) :
    RelCT isa (fun a b => SDone Nw s₀ C A P W D R N L a ∧ SDone Nw s₀' C A P W D R N L b) (.block sivIn)
      fun a b => SPre s₀ C D P W R L a ∧ SPre s₀' C D P W R L b := by
  obtain ⟨_, hA⟩ : ∃ hc, (taint.check (Taint.ofRegs [.x19]) (.block (sivIn.take 1)) hc).isSome = true :=
    ⟨_, by taint_decide⟩
  obtain ⟨_, hB⟩ : ∃ hc, (taint.check (Taint.ofRegs [.x9, .x19]) (.block (sivIn.drop 1)) hc).isSome = true :=
    ⟨_, by taint_decide⟩
  have head {σ : State} (e : EPre Nw σ C A P W D R N L) (hT : SivArg Nw σ P W D T L) {s : State}
      (hs : SDone Nw σ C A P W D R N L s) :
      WP isa (.block (sivIn.take 1)) s fun t => t.gpr .x9 = T ∧ t.gpr .x19 = W ∧ t.sp = σ.sp := by
    have hr := hs.spre.regs
    have r₂ := e.env.inRW hr.rd hr.wr (d := 248) (n := 8) (by have := sivOffs; omega)
    have hl := hs.slot hT
    simp only [Slot, Mem.readW, BitVec.setWidth_eq] at hl
    exact WP.of_runBlock ⟨_, by
      simp only [↓reduceIte, Nat.reduceLT, Nat.reduceMod, Nat.reduceMul, and_self, sivIn, List.take,
        runBlock_cons, runStep_some, runBlock_nil, exec, addr, State.load, Size.bytes, Size.bits,
        Option.bind_some, Option.map_some, BitVec.setWidth_eq, hr.x19, r₂, hl]
      rfl, by simp [gpr_write], by simp [gpr_write, hr.x19], by rw [← hr.sp]; rfl⟩
  have a := (RelCT.taint (A := taint)
    (P := fun (a b : State) => SDone Nw s₀ C A P W D R N L a ∧ SDone Nw s₀' C A P W D R N L b) _
    (fun a b hab => agree_of (by rw [hab.1.spre.regs.sp, hab.2.spre.regs.sp, hq]) fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [hab.1.spre.regs.x19, hab.2.spre.regs.x19]) hA).wp
    (F₁ := fun (t : State) => t.gpr .x9 = T ∧ t.gpr .x19 = W ∧ t.sp = s₀.sp)
    (F₂ := fun (t : State) => t.gpr .x9 = T ∧ t.gpr .x19 = W ∧ t.sp = s₀'.sp)
    fun a b hab => ⟨head h hT hab.1, head h' hT' hab.2⟩
  have b := RelCT.taint (A := taint)
    (P := fun (a b : State) => (a.gpr .x9 = T ∧ a.gpr .x19 = W ∧ a.sp = s₀.sp) ∧
      b.gpr .x9 = T ∧ b.gpr .x19 = W ∧ b.sp = s₀'.sp) _
    (fun a b hab => agree_of (by rw [hab.1.2.2, hab.2.2.2, hq]) fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [hab.1.1, hab.2.1]
      · rw [hab.1.2.1, hab.2.2.1]) hB
  rw [show (Code.block sivIn : Prog isa) = .block (sivIn.take 1 ++ sivIn.drop 1) by
    rw [List.take_append_drop]]
  refine ((RelCT.block_append ((a.mono (fun _ _ p => p) fun _ _ p => p.2).seq b)).wp
    (F₁ := SPre s₀ C D P W R L) (F₂ := SPre s₀' C D P W R L) fun a b hab => ?_).mono
    (fun _ _ p => p) fun _ _ p => p.2
  rw [List.take_append_drop]
  exact ⟨WP.mono (sivIn_wp h hT hab.1) fun _ p => p.1, WP.mono (sivIn_wp h' hT' hab.2) fun _ p => p.1⟩

theorem decrypt_rel (v : Proof.CmacAes.AArch64.UpdateImpl) (hv : NwOk v Nw) (h : EPre Nw s₀ C A P W D R N L)
    (h' : EPre Nw s₀' C A P W D R N L) {T : Addr} (hT : SivArg Nw s₀ P W D T L) (hT' : SivArg Nw s₀' P W D T L)
    (hq : EPub s₀ s₀' A N) :
    RelCT isa (fun a b => a = s₀ ∧ b = s₀') (decrypt v.callee v.ctr.callee v.ctr.suffix) fun _ _ => True :=
  (encS2v_rel v hv h h' hq).seq ((sivIn_rel h h' hT hT' hq.sp).seq
    (openTail_rel v hv h.env h'.env hq.sp h.cp h.pw h'.pw))

end VG.Proof.AesSiv.AArch64
