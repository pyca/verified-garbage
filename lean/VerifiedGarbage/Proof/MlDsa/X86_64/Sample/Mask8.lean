module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.ExpandMask8
public import VerifiedGarbage.Proof.Sha3.X86_64.X4.Shake66
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.M4Verified
public import VerifiedGarbage.Proof.MlDsa.X86_64.Pack.Unpack
public import VerifiedGarbage.Proof.MlDsa.Contract
import VerifiedGarbage.Proof.MlDsa.Arith.Mem
import VerifiedGarbage.Proof.MlDsa.Sample.Hash
import VerifiedGarbage.Proof.MlKem.X86_64.FragCall
import VerifiedGarbage.Proof.MlKem.X86_64.ArithOk
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
import VerifiedGarbage.Proof.MlKem.X86_64.Rel
import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejNttCT
import VerifiedGarbage.Proof.Sha3.Arith
public meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.ExpandMask8
meta import VerifiedGarbage.Proof.Sha3.X86_64.X4.Shake66
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.M4Verified
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Pack.Unpack
meta import VerifiedGarbage.Proof.MlDsa.Contract
meta import VerifiedGarbage.Proof.MlDsa.Arith.Mem
meta import VerifiedGarbage.Proof.MlDsa.Sample.Hash
meta import VerifiedGarbage.Proof.MlKem.X86_64.FragCall
meta import VerifiedGarbage.Proof.MlKem.X86_64.ArithOk
meta import VerifiedGarbage.Proof.MlKem.Mem
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.X86_64.RelCT
meta import VerifiedGarbage.Proof.MlKem.X86_64.Rel
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejNttCT
meta import VerifiedGarbage.Proof.Sha3.Arith

/-!
# ML-DSA on x86-64: `vg_mldsa_expand_mask_poly8`

As `vg_mldsa_rej_ntt_poly8` (`Rej8.lean`): after `fills`, the scratch space
holds 680 bytes of SHAKE256 of each seed (`Shake66.correct`); after `step
K`, polynomial `K` is the seed's polynomial of `ExpandMask` (`PC`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Mask8

open VG VG.X86_64
open VG.Impl.MlDsa.X86_64.Sample.Mask8
open VG.Impl.Sha3.X86_64.Shake34 (nS)
open VG.Impl.Sha3.X86_64.Shake66 (shake66)
open VG.Impl.MlKem.X86_64 (at_)
open VG.Proof.MlKem.X86_64 (Keep relInv taintRel relStart Rel2 pR retR ret_disj24 clear_callee stk_disj24' ce_bytesAt24 ce_gpr' WP.keep nosp_of
  gprPreserved_of dArg)
open VG.Proof.MlKem.X86_64.S4 (sx_ofNat)
open VG.Proof.MlKem (bytesAt_frame)
open VG.Proof.MlDsa.X86_64.Sample (emK gOf expandMask_correct expandMask_ct nil_regs)
open VG.Proof.MlDsa.X86_64.Pack (UnpackY.K UnpackY.uLen UnpackY.UnpackerOk)
open VG.Impl.MlDsa.X86_64.Pack (Unpacker)
open VG.Proof.MlDsa.X86_64.Mask4 (em_nosp em_depth H_getD)
open VG.Proof.Sha3.X86_64.Shake66 (shK)
open VG.Proof.Sha3.Seed66 (sByte)
open VG.Proof.MlDsa.Arith (polyIs_frame)
open VG.Proof.MlDsa.Sample (H_length)
open VG.Spec.MlDsa (H toRq bitUnpack bitlen)
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlDsa (PolyIs poly4 seed66 expandMask8Contract expandMask8Sig)

/-- `vg_mldsa_expand_mask_poly8(seeds = rdi, gamma1 = esi, a = rdx, scratch = rcx)`, with 24 bytes of stack below `rsp`. -/
def em8K : Contract isa where
  pre s :=
    s.rd = [⟨s.gpr .rdi, 528⟩] ∧ s.wr = [⟨s.gpr .rdx, 8192⟩, ⟨s.gpr .rcx, 7840⟩] ∧
    Region.Disjoint ⟨s.gpr .rdi, 528⟩ ⟨s.gpr .rdx, 8192⟩ ∧ Region.Disjoint ⟨s.gpr .rdi, 528⟩ ⟨s.gpr .rcx, 7840⟩ ∧
    Region.Disjoint ⟨s.gpr .rdx, 8192⟩ ⟨s.gpr .rcx, 7840⟩ ∧
    (retR s).Disjoint ⟨s.gpr .rdi, 528⟩ ∧ (retR s).Disjoint ⟨s.gpr .rdx, 8192⟩ ∧
    (retR s).Disjoint ⟨s.gpr .rcx, 7840⟩ ∧
    (below (s.gpr .rsp) 24).Disjoint ⟨s.gpr .rdi, 528⟩ ∧ (below (s.gpr .rsp) 24).Disjoint ⟨s.gpr .rdx, 8192⟩ ∧
    (below (s.gpr .rsp) 24).Disjoint ⟨s.gpr .rcx, 7840⟩ ∧
    (s.gpr .rdx).toNat + 8192 ≤ 2 ^ 64 ∧ (s.gpr .rcx).toNat + 7840 ≤ 2 ^ 64 ∧
    (gOf s = 2 ^ 17 ∨ gOf s = 2 ^ 19)
  post s s' := ∀ k < 8, PolyIs s'.mem (poly4 (s.gpr .rdx) k)
    (toRq (bitUnpack (H (seed66 s.mem (s.gpr .rdi) k) (32 * (1 + bitlen (gOf s - 1)))) (gOf s - 1) (gOf s)))
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ (s₁.gpr .rsi).setWidth 32 = (s₂.gpr .rsi).setWidth 32 ∧
    s₁.gpr .rdx = s₂.gpr .rdx ∧ s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .rsp = s₂.gpr .rsp

section
variable (σ : State)
abbrev sd : Addr := σ.gpr .rdi
abbrev aP : Addr := σ.gpr .rdx
abbrev scr : Addr := σ.gpr .rcx
/-- Seed `k`. -/
abbrev B (k : Nat) : List Byte := seed66 σ.mem (sd σ) k
abbrev sdR : Region := ⟨sd σ, 528⟩
abbrev aR : Region := ⟨aP σ, 8192⟩
abbrev scrR : Region := ⟨scr σ, 7840⟩
abbrev stkR : Region := below (σ.gpr .rsp) 24
/-- `scratch + off`. -/
abbrev at' (off : Nat) : Addr := scr σ + BitVec.ofNat 64 off
/-- The length of a polynomial's encoding. -/
abbrev eLen : Nat := 32 * (1 + bitlen (gOf σ - 1))
/-- `ExpandMask`'s polynomial for seed `k`. -/
abbrev P (k : Nat) : Spec.MlDsa.Poly := toRq (bitUnpack (H (B σ k) (eLen σ)) (gOf σ - 1) (gOf σ))
end

/-- The precondition, by name. -/
structure Pre (σ : State) : Prop where
  rd : σ.rd = [sdR σ]
  wr : σ.wr = [aR σ, scrR σ]
  sd_a : (sdR σ).Disjoint (aR σ)
  sd_scr : (sdR σ).Disjoint (scrR σ)
  a_scr : (aR σ).Disjoint (scrR σ)
  ret_sd : (retR σ).Disjoint (sdR σ)
  ret_a : (retR σ).Disjoint (aR σ)
  ret_scr : (retR σ).Disjoint (scrR σ)
  stk_sd : (stkR σ).Disjoint (sdR σ)
  stk_a : (stkR σ).Disjoint (aR σ)
  stk_scr : (stkR σ).Disjoint (scrR σ)
  a_lt : (aP σ).toNat + 8192 ≤ 2 ^ 64
  scr_lt : (scr σ).toNat + 7840 ≤ 2 ^ 64
  gamma : gOf σ = 2 ^ 17 ∨ gOf σ = 2 ^ 19

theorem pre_of {σ : State} (h : em8K.pre σ) : Pre σ :=
  let ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

/-- What holds between the pieces, with the output of `F` seeds in the scratch space and `K` polynomials. -/
structure PC (σ : State) (F K : Nat) (s : State) : Prop where
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  rbx : s.gpr .rbx = scr σ
  r12 : s.gpr .r12 = sd σ
  r13 : s.gpr .r13 = aP σ
  r14 : s.gpr .r14 = σ.gpr .rsi
  rsp : s.gpr .rsp = σ.gpr .rsp
  rbp : s.gpr .rbp = σ.gpr .rbp
  r15 : s.gpr .r15 = σ.gpr .r15
  saved : ∀ i < 4, s.mem.readW (at' σ (oSave + 8 * i)) 64 = σ.gpr (saved.getD i .rbx)
  frame : Frame [aR σ, scrR σ, stkR σ] σ.mem s.mem
  buf : ∀ k < F, ∀ p < 680, s.mem (at' σ (680 * k + p)) = sByte (B σ k) p
  polys : ∀ k < K, PolyIs s.mem (poly4 (aP σ) k) (P σ k)

section
variable {σ : State} (hp : Pre σ)
include hp

omit hp in
/-- `PC` after code that writes no memory and keeps its registers. -/
theorem PC.keep {F K : Nat} {s s' : State} (h : PC σ F K s) (hm : s'.mem = s.mem) {rs : List Reg}
    (hk : Keep rs s s') (hrs : ∀ r ∈ [Reg.rbx, .r12, .r13, .r14, .rsp, .rbp, .r15], r ∉ rs) : PC σ F K s' :=
  ⟨hk.2.1.trans h.rd, hk.2.2.trans h.wr, by rw [hk.gpr (hrs .rbx (by simp)), h.rbx], by rw [hk.gpr (hrs .r12 (by simp)), h.r12],
    by rw [hk.gpr (hrs .r13 (by simp)), h.r13], by rw [hk.gpr (hrs .r14 (by simp)), h.r14],
    by rw [hk.gpr (hrs .rsp (by simp)), h.rsp], by rw [hk.gpr (hrs .rbp (by simp)), h.rbp],
    by rw [hk.gpr (hrs .r15 (by simp)), h.r15], by rw [hm]; exact h.saved, by rw [hm]; exact h.frame, by rw [hm]; exact h.buf,
    by rw [hm]; exact h.polys⟩

omit hp in
theorem sub_scr {a n : Nat} (h : a + n ≤ 7840) : Region.Sub ⟨at' σ a, n⟩ (scrR σ) := Offset.sub_base _ h

omit hp in
theorem sub_poly {K : Nat} (hK : K < 8) : Region.Sub (pR (poly4 (aP σ) K)) (aR σ) := Offset.sub_base _ (by omega_using [hK])

omit hp in
theorem sub_sd {a n : Nat} (h : a + n ≤ 528) : Region.Sub ⟨sd σ + BitVec.ofNat 64 a, n⟩ (sdR σ) := Offset.sub_base _ h

omit hp in
theorem below_le {n : Nat} (hn : n ≤ 24) : Region.Sub (below (σ.gpr .rsp) n) (stkR σ) := below_sub hn (by decide)

/-- `PC` after a call that writes polynomial `K`, the working space and the stack. -/
theorem PC.call {F K : Nat} (hF : F ≤ 8) (hK : K < 8) {s s' : State} (h : PC σ F K s) (hrd : s'.rd = s.rd)
    (hwr : s'.wr = s.wr) (hg : ∀ r ∈ calleeSaved, s'.gpr r = s.gpr r)
    (hf : Frame [pR (poly4 (aP σ) K), ⟨at' σ oWork, 2368⟩, stkR σ] s.mem s'.mem) : PC σ F K s' := by
  have hd : ∀ a n, a + n ≤ 5440 ∨ 7808 ≤ a ∧ a + n ≤ 7840 →
      ∀ r ∈ [pR (poly4 (aP σ) K), ⟨at' σ oWork, 2368⟩, stkR σ], Region.Disjoint ⟨at' σ a, n⟩ r := by
    intro a n han r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (hp.a_scr.symm.sub_left (sub_scr (by omega_using [han]))).sub_right (sub_poly hK)
    · exact Offset.disjoint _ (by simp only [oWork]; omega_using [han]) (by omega_using [han]) (by simp only [oWork]; omega_using [])
    · exact (hp.stk_scr.sub_right (sub_scr (by omega_using [han]))).symm
  refine ⟨hrd.trans h.rd, hwr.trans h.wr, by rw [hg .rbx (by decide), h.rbx], by rw [hg .r12 (by decide), h.r12],
    by rw [hg .r13 (by decide), h.r13], by rw [hg .r14 (by decide), h.r14], by rw [hg .rsp (by decide), h.rsp],
    by rw [hg .rbp (by decide), h.rbp], by rw [hg .r15 (by decide), h.r15], fun i hi => ?_, h.frame.trans (hf.sub ?_),
    fun k hk p hp' => ?_, fun k hk => ?_⟩
  · rw [hf.readW (Region.contains_self _ _) (hd _ _ (by simp only [oSave]; omega_using [hi])) (by decide)]
    exact h.saved i hi
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨aR σ, by simp, sub_poly hK⟩
    · exact ⟨scrR σ, by simp, sub_scr (by simp only [oWork]; omega_using [])⟩
    · exact ⟨stkR σ, by simp, fun _ h => h⟩
  · rw [← h.buf k hk p hp']
    have := hf.bytes (R := ⟨at' σ (680 * k), 680⟩) (hd _ _ (by omega_using [hk, hF])) (by simp) hp'
    simpa only [at', Offset.add_add] using this
  · refine polyIs_frame hf (fun r hr => ?_) (h.polys k hk)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact Offset.disjoint (aP σ) (d := 1024 * k) (n := 1024) (e := 1024 * K) (k := 1024) (by omega_using [hk]) (by omega_using [hK, hk])
        (by omega_using [hK])
    · exact (hp.a_scr.sub_left (sub_poly (by omega_using [hK, hk]))).sub_right (sub_scr (by simp only [oWork]; omega_using []))
    · exact (hp.stk_a.sub_right (sub_poly (by omega_using [hK, hk]))).symm

/-! ## The calls -/

omit hp in
theorem sh_nosp (w : Bool) : NoSp (shake66 w) := nosp_of (by cases w <;> decide +kernel)
omit hp in
theorem sh_depth (w : Bool) : (shake66 w).depth = 1 := by cases w <;> decide +kernel

theorem seed_bytes {K : Nat} (hK : K < 8) {m : Mem} (hf : Frame [aR σ, scrR σ, stkR σ] σ.mem m) :
    bytesAt m (sd σ + BitVec.ofNat 64 (66 * K)) 66 = B σ K := by
  rw [bytesAt_frame hf (by simpa using ⟨hp.sd_a.sub_left (sub_sd (by omega_using [hK])),
    hp.sd_scr.sub_left (sub_sd (by omega_using [hK])), (hp.stk_sd.sub_right (sub_sd (by omega_using [hK]))).symm⟩)
    (by decide)]
  rfl

theorem work_lt : (at' σ oWork).toNat + 2048 ≤ 2 ^ 64 := by
  have := hp.scr_lt
  rw [at', Offset.toNat_add_ofNat, Nat.mod_eq_of_lt (show oWork < 2 ^ 64 by decide),
    Nat.mod_eq_of_lt (by simp only [oWork]; omega_using [this])]
  simp only [oWork]; omega_using [this]

theorem eLen_le : eLen σ ≤ 640 := by
  rw [eLen]; rcases hp.gamma with h | h <;> rw [h] <;> decide

/-! ### The baseline: `vg_mldsa_expand_mask_poly` on each seed -/

/-- The arguments of the call of `vg_mldsa_expand_mask_poly` on seed `K`. -/
structure ArgS (σ : State) (F K : Nat) (s : State) : Prop where
  pc : PC σ F K s
  rdi : s.gpr .rdi = sd σ + BitVec.ofNat 64 (66 * K)
  rsi : s.gpr .rsi = σ.gpr .rsi
  rdx : s.gpr .rdx = poly4 (aP σ) K
  rcx : s.gpr .rcx = at' σ oWork

omit hp in
theorem sargs_ok {F K : Nat} (hK : K < 8) {s : State} (h : PC σ F K s) :
    WP isa (.block [.mov .rdi (.reg .r12), .alu .add .rdi (.imm (BitVec.ofNat 32 (66 * K))), .mov .rsi (.reg .r14),
      .mov .rdx (.reg .r13), .alu .add .rdx (.imm (BitVec.ofNat 32 (1024 * K))), .mov .rcx (.reg .rbx),
      .alu .add .rcx (.imm (BitVec.ofNat 32 oWork))]) s (ArgS σ F K) :=
  WP.mono (WP.keep [.rdi, .rsi, .rdx, .rcx] (Q := fun s' => s'.mem = s.mem ∧
      s'.gpr .rdi = sd σ + BitVec.ofNat 64 (66 * K) ∧ s'.gpr .rsi = σ.gpr .rsi ∧ s'.gpr .rdx = poly4 (aP σ) K ∧
      s'.gpr .rcx = at' σ oWork)
    (by xrun [h.r12, h.r13, h.r14, h.rbx, sx_ofNat (x := 66 * K) (by omega_using [hK]),
          sx_ofNat (x := 1024 * K) (by omega_using [hK]), sx_ofNat (x := oWork) (by decide)]; rfl) rfl)
    fun _ ⟨⟨hm, hdi, hsi, hdx, hcx⟩, k⟩ => ⟨h.keep hm k (by decide), hdi, hsi, hdx, hcx⟩

/-- The regions of the call. -/
abbrev sRd (σ : State) (K : Nat) : List Region := [⟨sd σ + BitVec.ofNat 64 (66 * K), 66⟩]
abbrev sWr (σ : State) (K : Nat) : List Region := [pR (poly4 (aP σ) K), ⟨at' σ oWork, 2048⟩]

theorem scov {F K : Nat} {s : State} (h : PC σ F K s) (hK : K < 8) :
    Covers (sRd σ K ++ sWr σ K) (s.rd ++ s.wr) ∧ Covers (sWr σ K) s.wr := by
  rw [h.rd, h.wr, hp.rd, hp.wr]
  refine ⟨Covers.of_sub fun r hr => ?_, Covers.of_sub fun r hr => ?_⟩ <;>
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  · rcases hr with rfl | rfl | rfl
    · exact ⟨sdR σ, by simp, 66 * K, rfl, by simp only; omega_using [hK]⟩
    · exact ⟨aR σ, by simp, 1024 * K, rfl, by simp only; omega_using [hK]⟩
    · exact ⟨scrR σ, by simp, oWork, rfl, by simp only [oWork]; omega_using []⟩
  · rcases hr with rfl | rfl
    · exact ⟨aR σ, by simp, 1024 * K, rfl, by simp only; omega_using [hK]⟩
    · exact ⟨scrR σ, by simp, oWork, rfl, by simp only [oWork]; omega_using []⟩

theorem sdk {K : Nat} (hK : K < 8) {s : State} (h : s.gpr .rsp = σ.gpr .rsp) :
    (below (s.gpr .rsp) 24).Disjoint ⟨sd σ + BitVec.ofNat 64 (66 * K), 66⟩ := by
  rw [h]; exact hp.stk_sd.sub_right (sub_sd (by omega_using [hK]))

theorem s_pre {F K : Nat} (hK : K < 8) {s : State} (h : ArgS σ F K s) :
    emK.pre (s.callEntry.withRegions (sRd σ K) (sWr σ K)) := by
  have hsp : s.gpr .rsp = σ.gpr .rsp := h.pc.rsp
  have kS := sdk hp hK hsp
  have kA : (below (s.gpr .rsp) 24).Disjoint (pR (poly4 (aP σ) K)) := by
    rw [hsp]; exact hp.stk_a.sub_right (sub_poly (σ := σ) hK)
  have kZ : (below (s.gpr .rsp) 24).Disjoint ⟨at' σ oWork, 2048⟩ := by
    rw [hsp]; exact hp.stk_scr.sub_right (sub_scr (by simp only [oWork]; omega_using []))
  simp only [emK, gOf, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr,
    ce_gpr' s (by decide : Reg.rdi ≠ .rsp), ce_gpr' s (by decide : Reg.rsi ≠ .rsp),
    ce_gpr' s (by decide : Reg.rdx ≠ .rsp), ce_gpr' s (by decide : Reg.rcx ≠ .rsp), h.rdi, h.rsi, h.rdx, h.rcx]
  exact ⟨trivial, trivial,
    (hp.sd_a.sub_left (sub_sd (by omega_using [hK]))).sub_right (sub_poly hK),
    (hp.sd_scr.sub_left (sub_sd (by omega_using [hK]))).sub_right (sub_scr (by simp only [oWork]; omega_using [])),
    (hp.a_scr.sub_left (sub_poly hK)).sub_right (sub_scr (by simp only [oWork]; omega_using [])),
    ret_disj24 s kS, ret_disj24 s kA, ret_disj24 s kZ, stk_disj24' s kS, stk_disj24' s kA, stk_disj24' s kZ,
    work_lt hp, hp.gamma⟩

theorem scall_ok {F K : Nat} (hF : F ≤ 8) (hK : K < 8) {s : State} (h : ArgS σ F K s) :
    WP isa (.call "vg_mldsa_expand_mask_poly" Impl.MlDsa.X86_64.Sample.expandMask) s (PC σ F (K + 1)) := by
  have hcv := scov hp h.pc hK
  refine WP.call expandMask_correct em_nosp (by rw [em_depth]; decide) (s_pre hp hK h) hcv.1 hcv.2
    fun s₃ hrd hwr hcs hf _ ⟨s₃', hm₃, _, hpost⟩ => ?_
  rw [em_depth, h.pc.rsp] at hf
  have h₃ : PC σ F K s₃ := h.pc.call hp hF hK hrd hwr hcs (hf.sub fun r hr => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl) | rfl
    · exact ⟨_, List.mem_cons_self, fun _ h => h⟩
    · exact ⟨⟨at' σ oWork, 2368⟩, by simp, by simpa using Offset.sub_base (at' σ oWork) (d := 0) (n := 2048) (k := 2368) (by decide)⟩
    · exact ⟨stkR σ, by simp, fun _ h => h⟩)
  simp only [emK, gOf, State.withRegions_gpr, State.withRegions_mem, ce_gpr' s (by decide : Reg.rdi ≠ .rsp),
    ce_gpr' s (by decide : Reg.rsi ≠ .rsp), ce_gpr' s (by decide : Reg.rdx ≠ .rsp), h.rdi, h.rsi, h.rdx, hm₃,
    ce_bytesAt24 s (n := 66) (by decide) (sdk hp hK h.pc.rsp), seed_bytes hp hK h.pc.frame] at hpost
  refine { h₃ with polys := fun k hk => ?_ }
  by_cases e : k = K
  · subst e; exact hpost
  · exact h₃.polys k (by omega_using [hk, e])

theorem scalar_ok {F K : Nat} (hF : F ≤ 8) (hK : K < 8) {s : State} (h : PC σ F K s) :
    WP isa (scalar K) s (PC σ F (K + 1)) :=
  WP.seq (WP.mono (sargs_ok hK h) fun _ h' => scall_ok hp hF hK h')

/-! ### From the output: `vg_mldsa_bit_unpack` -/

/-- The arguments of the unpacking of the output of seed `K`. -/
structure ArgP (σ : State) (F K : Nat) (s : State) : Prop where
  pc : PC σ F K s
  rdi : s.gpr .rdi = at' σ (680 * K)
  rcx : s.gpr .rcx = σ.gpr .rsi
  r8 : s.gpr .r8 = poly4 (aP σ) K

omit hp in
theorem pargs_ok {F K : Nat} (hK : K < 8) {s : State} (h : PC σ F K s) :
    WP isa (.block [.mov .rdi (.reg .rbx), .alu .add .rdi (.imm (BitVec.ofNat 32 (680 * K))), .mov .rcx (.reg .r14),
      .mov .r8 (.reg .r13), .alu .add .r8 (.imm (BitVec.ofNat 32 (1024 * K)))]) s (ArgP σ F K) :=
  WP.mono (WP.keep [.rdi, .rcx, .r8] (Q := fun s' => s'.mem = s.mem ∧
      s'.gpr .rdi = at' σ (680 * K) ∧ s'.gpr .rcx = σ.gpr .rsi ∧ s'.gpr .r8 = poly4 (aP σ) K)
    (by xrun [h.r13, h.r14, h.rbx, sx_ofNat (x := 680 * K) (by omega_using [hK]),
          sx_ofNat (x := 1024 * K) (by omega_using [hK])]; rfl) rfl)
    fun _ ⟨⟨hm, hdi, hcx, h8⟩, k⟩ => ⟨h.keep hm k (by decide), hdi, hcx, h8⟩

abbrev pRd (σ : State) (K : Nat) : List Region := [⟨at' σ (680 * K), eLen σ⟩]
abbrev pWr (σ : State) (K : Nat) : List Region := [pR (poly4 (aP σ) K)]

theorem pcov {F K : Nat} {s : State} (h : PC σ F K s) (hK : K < 8) :
    Covers (pRd σ K ++ pWr σ K) (s.rd ++ s.wr) ∧ Covers (pWr σ K) s.wr := by
  have hl := eLen_le hp
  rw [h.rd, h.wr, hp.rd, hp.wr]
  refine ⟨Covers.of_sub fun r hr => ?_, Covers.of_sub fun r hr => ?_⟩ <;>
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  · rcases hr with rfl | rfl
    · exact ⟨scrR σ, by simp, 680 * K, rfl, by simp only; omega_using [hK, hl]⟩
    · exact ⟨aR σ, by simp, 1024 * K, rfl, by simp only; omega_using [hK]⟩
  · subst hr
    exact ⟨aR σ, by simp, 1024 * K, rfl, by simp only; omega_using [hK]⟩

theorem p_pre {F K : Nat} (hK : K < 8) {s : State} (h : ArgP σ F K s) :
    UnpackY.K.pre (s.callEntry.withRegions (pRd σ K) (pWr σ K)) := by
  have kA : (below (s.gpr .rsp) 24).Disjoint (pR (poly4 (aP σ) K)) := by
    rw [h.pc.rsp]; exact hp.stk_a.sub_right (sub_poly (σ := σ) hK)
  have hl : 32 * (1 + bitlen (((σ.gpr .rsi).setWidth 32).toNat - 1)) ≤ 640 := eLen_le hp
  simp only [UnpackY.K, UnpackY.uLen, dArg, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr,
    ce_gpr' s (by decide : Reg.rdi ≠ .rsp), ce_gpr' s (by decide : Reg.rcx ≠ .rsp), ce_gpr' s (by decide : Reg.r8 ≠ .rsp),
    h.rdi, h.rcx, h.r8]
  exact ⟨trivial, trivial, (hp.a_scr.sub_left (sub_poly hK)).symm.sub_left (sub_scr (by omega_using [hK, hl])),
    ret_disj24 s kA, hp.gamma⟩

/-- The encoding of polynomial `K` is in the output of seed `K`. -/
theorem pbytes {F K : Nat} (hK : K < F) {s : State} (h : PC σ F K s) :
    bytesAt s.mem (at' σ (680 * K)) (eLen σ) = H (B σ K) (eLen σ) := by
  have hl := eLen_le hp
  refine List.ext_getElem (by rw [VG.Proof.Sha3.bytesAt_length, H_length]) fun i h1 h2 => ?_
  rw [VG.Proof.Sha3.bytesAt_length] at h1
  have e := H_getD (B σ K) h1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at e
  rw [e, VG.Proof.MlKem.bytesAt_getElem, at', Offset.add_add]
  exact h.buf K hK i (by omega_using [h1, hl])

theorem pcall_ok {u : Unpacker} (hu : UnpackY.UnpackerOk u) {F K : Nat} (hF : F ≤ 8) (hK : K < F) {s : State} (h : ArgP σ F K s) :
    WP isa (.call u.1 u.2) s (PC σ F (K + 1)) := by
  have hK8 : K < 8 := by omega_using [hF, hK]
  have hcv := pcov hp h.pc hK8
  refine WP.call hu.correct hu.nosp (by rw [hu.depth]; decide) (p_pre hp hK8 h) hcv.1 hcv.2
    fun s₃ hrd hwr hcs hf _ ⟨s₃', hm₃, _, hpost⟩ => ?_
  rw [hu.depth, h.pc.rsp] at hf
  have h₃ : PC σ F K s₃ := h.pc.call hp hF hK8 hrd hwr hcs (hf.sub fun r hr => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_cons_self, fun _ h => h⟩
    · exact ⟨stkR σ, by simp, below_le (by decide)⟩)
  have hd : 32 * (1 + bitlen (((σ.gpr .rsi).setWidth 32).toNat - 1)) ≤ 640 := eLen_le hp
  simp only [UnpackY.K, UnpackY.uLen, dArg, State.withRegions_gpr, State.withRegions_mem, ce_gpr' s (by decide : Reg.rdi ≠ .rsp),
    ce_gpr' s (by decide : Reg.rcx ≠ .rsp), ce_gpr' s (by decide : Reg.r8 ≠ .rsp), h.rdi, h.rcx, h.r8, hm₃] at hpost
  rw [ce_bytesAt24 s (by omega_using [hd]) (by
      rw [h.pc.rsp]; exact hp.stk_scr.sub_right (sub_scr (by omega_using [hK8, hd]))), pbytes hp hK h.pc] at hpost
  refine { h₃ with polys := fun k hk => ?_ }
  by_cases e : k = K
  · subst e; exact hpost
  · exact h₃.polys k (by omega_using [hk, e])

theorem vector_ok {u : Unpacker} (hu : UnpackY.UnpackerOk u) {F K : Nat} (hF : F ≤ 8) (hK : K < F) {s : State} (h : PC σ F K s) :
    WP isa (vector u K) s (PC σ F (K + 1)) :=
  WP.seq (WP.mono (pargs_ok (by omega_using [hF, hK]) h) fun _ h' => pcall_ok hp hu hF hK h')

/-- How many seeds `fills` writes the output of. -/
abbrev nF : Option Bool → Nat := fun w => if w.isSome then 8 else 0

omit hp in
theorem nF_le (w : Option Bool) : nF w ≤ 8 := by rcases w with _ | _ | _ <;> decide

theorem step_ok {w : Option Bool} {u : Unpacker} (hu : UnpackY.UnpackerOk u) {K : Nat} (hK : K < 8) {s : State} (h : PC σ (nF w) K s) :
    WP isa (step w u K) s (PC σ (nF w) (K + 1)) := by
  rcases w with _ | w
  · exact scalar_ok hp (by decide) hK h
  · exact vector_ok hp hu (F := 8) (by decide) hK h

theorem steps_ok {w : Option Bool} {u : Unpacker} (hu : UnpackY.UnpackerOk u) : ∀ {n : Nat}, n ≤ 8 → ∀ {s : State}, PC σ (nF w) 0 s →
    WP isa (steps w u n) s (PC σ (nF w) n)
  | 0, _, _, h => WP.block_nil h
  | n + 1, hn, _, h => WP.seq (WP.mono (steps_ok hu (by omega_using [hn]) h) fun _ h' => step_ok hp hu hn h')

/-! ## Filling the output -/

/-- The arguments of `shake66 w` for the seeds from `4 g` on. -/
structure ArgF (σ : State) (g : Nat) (s : State) : Prop where
  pc : PC σ (4 * g) 0 s
  rdi : s.gpr .rdi = sd σ + BitVec.ofNat 64 (264 * g)
  rsi : s.gpr .rsi = at' σ (2720 * g)
  rdx : s.gpr .rdx = at' σ oWork

omit hp in
theorem fargs_ok {g : Nat} (hg : g < 2) {s : State} (h : PC σ (4 * g) 0 s) :
    WP isa (.block [.mov .rdi (.reg .r12), .alu .add .rdi (.imm (BitVec.ofNat 32 (264 * g))), .mov .rsi (.reg .rbx),
      .alu .add .rsi (.imm (BitVec.ofNat 32 (2720 * g))), .mov .rdx (.reg .rbx), .alu .add .rdx (.imm (BitVec.ofNat 32 oWork))])
      s (ArgF σ g) :=
  WP.mono (WP.keep [.rdi, .rsi, .rdx] (Q := fun s' => s'.mem = s.mem ∧
      s'.gpr .rdi = sd σ + BitVec.ofNat 64 (264 * g) ∧ s'.gpr .rsi = at' σ (2720 * g) ∧ s'.gpr .rdx = at' σ oWork)
    (by xrun [h.r12, h.rbx, sx_ofNat (x := 264 * g) (by omega_using [hg]), sx_ofNat (x := 2720 * g) (by omega_using [hg]),
          sx_ofNat (x := oWork) (by decide)]) rfl)
    fun _ ⟨⟨hm, hdi, hsi, hdx⟩, k⟩ => ⟨h.keep hm k (by decide), hdi, hsi, hdx⟩

abbrev fRd (σ : State) (w : Bool) (g : Nat) : List Region := [⟨sd σ + BitVec.ofNat 64 (264 * g), 66 * nS w⟩]
abbrev fWr (σ : State) (w : Bool) (g : Nat) : List Region := [⟨at' σ (2720 * g), 680 * nS w⟩, ⟨at' σ oWork, 2368⟩]

theorem fcov {w : Bool} {g : Nat} {s : State} (h : PC σ (4 * g) 0 s) (hg : 4 * g + nS w ≤ 8) :
    Covers (fRd σ w g ++ fWr σ w g) (s.rd ++ s.wr) ∧ Covers (fWr σ w g) s.wr := by
  rw [h.rd, h.wr, hp.rd, hp.wr]
  refine ⟨Covers.of_sub fun r hr => ?_, Covers.of_sub fun r hr => ?_⟩ <;>
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  · rcases hr with rfl | rfl | rfl
    · exact ⟨sdR σ, by simp, 264 * g, rfl, by simp only; omega_using [hg]⟩
    · exact ⟨scrR σ, by simp, 2720 * g, rfl, by simp only; omega_using [hg]⟩
    · exact ⟨scrR σ, by simp, oWork, rfl, by simp only [oWork]; omega_using []⟩
  · rcases hr with rfl | rfl
    · exact ⟨scrR σ, by simp, 2720 * g, rfl, by simp only; omega_using [hg]⟩
    · exact ⟨scrR σ, by simp, oWork, rfl, by simp only [oWork]; omega_using []⟩

theorem f_pre {w : Bool} {g : Nat} {s : State} (h : ArgF σ g s) (hg : 4 * g + nS w ≤ 8) :
    (shK w).clear.pre (s.callEntry.withRegions (fRd σ w g) (fWr σ w g)) := by
  have kO : (below (s.gpr .rsp) 24).Disjoint ⟨at' σ (2720 * g), 680 * nS w⟩ := by
    rw [h.pc.rsp]; exact hp.stk_scr.sub_right (sub_scr (by omega_using [hg]))
  have kW : (below (s.gpr .rsp) 24).Disjoint ⟨at' σ oWork, 2368⟩ := by
    rw [h.pc.rsp]; exact hp.stk_scr.sub_right (sub_scr (by decide))
  have kS : (below (s.gpr .rsp) 24).Disjoint ⟨sd σ + BitVec.ofNat 64 (264 * g), 66 * nS w⟩ := by
    rw [h.pc.rsp]; exact hp.stk_sd.sub_right (sub_sd (by omega_using [hg]))
  refine ⟨?_, VG.Proof.MlKem.X86_64.clear_callee s (by simpa using ⟨kS, kO, kW⟩)⟩
  simp only [shK, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr,
    ce_gpr' s (by decide : Reg.rdi ≠ .rsp), ce_gpr' s (by decide : Reg.rsi ≠ .rsp),
    ce_gpr' s (by decide : Reg.rdx ≠ .rsp), h.rdi, h.rsi, h.rdx]
  exact ⟨trivial, trivial, (hp.sd_scr.sub_left (sub_sd (by omega_using [hg]))).sub_right (sub_scr (by omega_using [hg])),
    (hp.sd_scr.sub_left (sub_sd (by omega_using [hg]))).sub_right (sub_scr (by decide)),
    Offset.disjoint _ (.inl (by simp only [oWork]; omega_using [hg])) (by omega_using [hg]) (by decide), ret_disj24 s kO, ret_disj24 s kW⟩

theorem fcall_ok {w : Bool} {n : String} {g : Nat} (hg : 4 * g + nS w ≤ 8) {s : State} (h : ArgF σ g s) :
    WP isa (.call n (shake66 w)) s (PC σ (4 * g + nS w) 0) := by
  have hcv := fcov hp h.pc hg
  refine WP.call VG.Proof.Sha3.X86_64.Shake66.correct (sh_nosp w) (by rw [sh_depth]; decide) (f_pre hp h hg) hcv.1 hcv.2
    fun s₃ hrd hwr hcs hf _ ⟨s₃', hm₃, hg₃, hpost⟩ => ?_
  rw [sh_depth, h.pc.rsp] at hf
  have hsub : Frame [scrR σ, stkR σ] s.mem s₃.mem := hf.sub fun r hr => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl) | rfl
    · exact ⟨scrR σ, by simp, sub_scr (by omega_using [hg])⟩
    · exact ⟨scrR σ, by simp, sub_scr (by decide)⟩
    · exact ⟨stkR σ, by simp, below_le (by decide)⟩
  have hd : ∀ a n, a + n ≤ 2720 * g ∨ 7808 ≤ a ∧ a + n ≤ 7840 →
      ∀ r ∈ fWr σ w g ++ [below (σ.gpr .rsp) (8 * (1 + 1))], Region.Disjoint ⟨at' σ a, n⟩ r := by
    intro a n han r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl) | rfl
    · exact Offset.disjoint _ (by omega_using [han, hg]) (by omega_using [han, hg]) (by omega_using [hg])
    · exact Offset.disjoint _ (by simp only [oWork]; omega_using [han, hg]) (by omega_using [han, hg]) (by decide)
    · exact ((hp.stk_scr.sub_right (sub_scr (by omega_using [han, hg]))).symm).sub_right (below_le (by decide))
  have a := h.pc
  refine ⟨hrd.trans a.rd, hwr.trans a.wr, by rw [hcs .rbx (by decide), a.rbx], by rw [hcs .r12 (by decide), a.r12],
    by rw [hcs .r13 (by decide), a.r13], by rw [hcs .r14 (by decide), a.r14], by rw [hcs .rsp (by decide), a.rsp],
    by rw [hcs .rbp (by decide), a.rbp], by rw [hcs .r15 (by decide), a.r15], fun i hi => ?_,
    a.frame.trans (hsub.sub fun r hr => ⟨r, by simp_all, fun _ h => h⟩), fun k hk p hp' => ?_,
    fun k hk => absurd hk (by omega_using [])⟩
  · rw [hf.readW (Region.contains_self _ _) (hd _ _ (by simp only [oSave]; omega_using [hi])) (by decide)]
    exact a.saved i hi
  · by_cases hk' : k < 4 * g
    · rw [← a.buf k hk' p hp']
      have := hf.bytes (R := ⟨at' σ (680 * k), 680⟩) (hd _ _ (by omega_using [hk'])) (by simp) hp'
      simpa only [at', Offset.add_add] using this
    · obtain ⟨j, rfl⟩ : ∃ j, k = 4 * g + j := ⟨k - 4 * g, by omega_using [hk']⟩
      have e := hpost j (by omega_using [hk]) p hp'
      simp only [State.withRegions_gpr, State.withRegions_mem, ce_gpr' s (by decide : Reg.rdi ≠ .rsp),
        ce_gpr' s (by decide : Reg.rsi ≠ .rsp), h.rdi, h.rsi, hm₃, at', Offset.add_add] at e
      rw [show 264 * g + 66 * j = 66 * (4 * g + j) by omega_using [], show 2720 * g + (680 * j + p) = 680 * (4 * g + j) + p by omega_using [],
        ce_bytesAt24 s (n := 66) (by decide) (sdk hp (by omega_using [hk, hg]) a.rsp), seed_bytes hp (by omega_using [hk, hg]) a.frame] at e
      exact e

theorem fill_ok {w : Bool} {g : Nat} (hg : 4 * g + nS w ≤ 8) {s : State} (h : PC σ (4 * g) 0 s) :
    WP isa (fill w g) s (PC σ (4 * g + nS w) 0) :=
  WP.seq (WP.mono (fargs_ok (by cases w <;> simp only [nS, Bool.cond_true, Bool.cond_false] at hg <;> omega_using [hg]) h)
    fun _ h' => fcall_ok hp hg h')

theorem fills_ok {w : Option Bool} {s : State} (h : PC σ 0 0 s) : WP isa (fills w) s (PC σ (nF w) 0) := by
  rcases w with _ | _ | _
  · exact WP.block_nil h
  · exact WP.seq (WP.mono (fill_ok hp (w := false) (g := 0) (by decide) h) fun _ h' => fill_ok hp (w := false) (g := 1) (by decide) h')
  · exact fill_ok hp (w := true) (g := 0) (by decide) h

/-! ## The function -/

theorem in_scr {a n : Nat} (h : a + n ≤ 7840) : InRegions σ.wr (at' σ a) n := by
  rw [hp.wr]; exact ⟨scrR σ, by simp, Offset.contains_base _ h (by omega_using [h])⟩

theorem pro_ok : WP isa (.block pro) σ (PC σ 0 0) := by
  rw [show pro = [.store (at_ .rcx 7808) .rbx, .store (at_ .rcx 7816) .r12, .store (at_ .rcx 7824) .r13,
    .store (at_ .rcx 7832) .r14, .mov .rbx (.reg .rcx), .mov .r12 (.reg .rdi), .mov .r13 (.reg .rdx), .mov .r14 (.reg .rsi)] from rfl]
  refine WP.mono (WP.keep [.rbx, .r12, .r13, .r14] (Q := fun s =>
      s.mem = (((σ.mem.writeW (at' σ 7808) (σ.gpr .rbx)).writeW (at' σ 7816) (σ.gpr .r12)).writeW (at' σ 7824)
          (σ.gpr .r13)).writeW (at' σ 7832) (σ.gpr .r14) ∧
        s.gpr .rbx = scr σ ∧ s.gpr .r12 = sd σ ∧ s.gpr .r13 = aP σ ∧ s.gpr .r14 = σ.gpr .rsi)
    (by xrun [in_scr hp (a := 7808) (n := 8) (by omega_using []), in_scr hp (a := 7816) (n := 8) (by omega_using []),
      in_scr hp (a := 7824) (n := 8) (by omega_using []), in_scr hp (a := 7832) (n := 8) (by omega_using [])])
    (by decide)) fun s1 ⟨⟨hm1, hbx, h12, h13, h14⟩, k1⟩ => ⟨k1.2.1, k1.2.2, hbx, h12, h13, h14,
      k1.gpr (by decide), k1.gpr (by decide), k1.gpr (by decide), fun i hi => ?_, ?_, fun k hk => absurd hk (by omega_using []),
      fun k hk => absurd hk (by omega_using [])⟩
  · rw [hm1]
    rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      simp (disch := omega_using []) only [oSave, Mem.readW_writeW_self64, VG.Proof.MlDsa.X86_64.Mask4.rd64_off, Nat.reduceMul, Nat.reduceAdd] <;> rfl
  · rw [hm1]
    have hin : ∀ a, a + 8 ≤ 7840 → (scrR σ).Contains (at' σ a) (64 / 8) := fun a ha =>
      Offset.contains_base _ (by omega_using [ha]) (by omega_using [ha])
    exact (((((Frame.refl _ _).writeW (by simp) _ (hin 7808 (by omega_using []))).writeW (by simp) _
      (hin 7816 (by omega_using []))).writeW (by simp) _ (hin 7824 (by omega_using []))).writeW (by simp) _
      (hin 7832 (by omega_using [])))

theorem epi_ok {F : Nat} {s : State} (h : PC σ F 8 s) : WP isa (.block epi) s fun s' => em8K.post σ s' ∧ gprPreserved σ s' := by
  have hin : ∀ a, a + 8 ≤ 7840 → InRegions (s.rd ++ s.wr) (at' σ a) 8 := fun a ha => by
    rw [h.rd, h.wr, hp.rd]
    obtain ⟨r, hr, hc⟩ := in_scr hp (a := a) (n := 8) ha
    exact ⟨r, List.mem_append_right _ hr, hc⟩
  rw [show epi = [.mov .rdx (.reg .rbx), .mov .rbx (.mem (at_ .rdx 7808)), .mov .r12 (.mem (at_ .rdx 7816)),
    .mov .r13 (.mem (at_ .rdx 7824)), .mov .r14 (.mem (at_ .rdx 7832))] from rfl]
  refine WP.mono (WP.keep [.rdx, .r14, .r13, .r12, .rbx] (Q := fun s' => s'.mem = s.mem ∧
      s'.gpr .r14 = s.mem.readW (at' σ 7832) 64 ∧ s'.gpr .r13 = s.mem.readW (at' σ 7824) 64 ∧
      s'.gpr .r12 = s.mem.readW (at' σ 7816) 64 ∧ s'.gpr .rbx = s.mem.readW (at' σ 7808) 64)
    (by xrun [hin 7808 (by decide), hin 7816 (by decide), hin 7824 (by decide), hin 7832 (by decide), h.rbx])
    (by decide)) fun s' ⟨⟨hm, h14, h13, h12, hbx⟩, k⟩ => ?_
  refine ⟨fun k hk => by rw [hm]; exact h.polys k hk, fun r hr => ?_, ?_⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hbx]; exact h.saved 0 (by decide)
    · rw [k.gpr (by decide)]; exact h.rbp
    · rw [k.gpr (by decide)]; exact h.rsp
    · rw [h12]; exact h.saved 1 (by decide)
    · rw [h13]; exact h.saved 2 (by decide)
    · rw [h14]; exact h.saved 3 (by decide)
    · rw [k.gpr (by decide)]; exact h.r15
  · rw [hm]
    exact h.frame.readW (Region.contains_self _ _) (by
      simpa using ⟨hp.ret_a, hp.ret_scr, Offset.base_disjoint_below (σ.gpr .rsp) (n := 24) (k := 8) (by omega_using [])⟩)
      (by decide)

end

theorem correct {w : Option Bool} {u : Unpacker} (hu : UnpackY.UnpackerOk u)
    (hm : (expandMask8 w u).allInstrs (fun i => !loadsMxcsr i) = true) (σ : State) (hs : em8K.pre σ) :
    ∃ t s', Exec isa (expandMask8 w u) σ t s' ∧ abiPreserved σ s' ∧ em8K.post σ s' := by
  have hp := pre_of hs
  obtain ⟨t, s', he, hF⟩ := WP.seq (WP.mono (pro_ok hp) fun _ h₀ => WP.seq (WP.mono (fills_ok hp (w := w) h₀) fun _ h₁ =>
    WP.seq (WP.mono (steps_ok hp hu (by decide) h₁) fun _ h₂ => epi_ok hp h₂)))
  exact ⟨t, s', he, abiPreserved_of_exec hm he hF.2, hF.1⟩

/-! ## Constant time -/

/-- Two runs, each in `I` from its entry state. -/
abbrev RR (I : State → State → Prop) := Rel2 em8K.pre em8K.pub I

/-- The registers that hold the pointers agree. -/
theorem pc_regs {F K : Nat} {x y : State} (h : RR (fun σ s => PC σ F K s) x y) : ∀ r ∈ [Reg.r12, .r13, .rbx], x.gpr r = y.gpr r := by
  obtain ⟨σ₁, σ₂, _, _, hq, h₁, h₂⟩ := h
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · rw [h₁.r12, h₂.r12]; exact hq.1
  · rw [h₁.r13, h₂.r13]; exact hq.2.2.1
  · rw [h₁.rbx, h₂.rbx]; exact hq.2.2.2.1

theorem nil_ct {P : State → State → Prop} : RelCT isa P (.block []) fun _ _ => True := taintRel [] nil_regs (by taint_decide)

theorem fill_ct {w : Bool} {g : Nat} (hg : 4 * g + nS w ≤ 8) :
    RelCT isa (RR fun σ s => PC σ (4 * g) 0 s) (fill w g) (RR fun σ s => PC σ (4 * g + nS w) 0 s) := by
  refine RelCT.seq (R := RR fun σ s => ArgF σ g s) (relInv (fun σ s _ h => fargs_ok (by cases w <;> simp only [nS, Bool.cond_true, Bool.cond_false] at hg <;> omega_using [hg]) h)
    (taintRel [.r12, .r13, .rbx] (fun _ _ h => pc_regs h) (hc := .block []) (by kernel_rfl))) (relInv (fun σ s hp h => fcall_ok (pre_of hp) hg h)
      (RelCT.callEx VG.Proof.Sha3.X86_64.Shake66.correct VG.Proof.Sha3.X86_64.Shake66.ct fun s₁ s₂ ⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩ => ?_))
  have hsp : s₁.gpr .rsp = s₂.gpr .rsp := by rw [h₁.pc.rsp, h₂.pc.rsp]; exact hq.2.2.2.2
  refine ⟨_, _, _, _, f_pre (pre_of p₁) h₁ hg, f_pre (pre_of p₂) h₂ hg, ?_, (fcov (pre_of p₁) h₁.pc hg).1, (fcov (pre_of p₁) h₁.pc hg).2,
    (fcov (pre_of p₂) h₂.pc hg).1, (fcov (pre_of p₂) h₂.pc hg).2, hsp⟩
  simp only [Contract.clear, shK, State.withRegions_gpr, State.callEntry_rsp,
    ce_gpr' _ (by decide : Reg.rdi ≠ .rsp), ce_gpr' _ (by decide : Reg.rsi ≠ .rsp),
    ce_gpr' _ (by decide : Reg.rdx ≠ .rsp), h₁.rdi, h₂.rdi, h₁.rsi, h₂.rsi, h₁.rdx, h₂.rdx]
  simp only [hq.1, hq.2.2.2.1, sd, at', scr, hsp, and_self]

theorem fills_ct {w : Option Bool} : RelCT isa (RR fun σ s => PC σ 0 0 s) (fills w) (RR fun σ s => PC σ (nF w) 0 s) := by
  rcases w with _ | _ | _
  · exact relInv (fun σ s _ h => WP.block_nil h) nil_ct
  · exact RelCT.seq (fill_ct (w := false) (g := 0) (by decide)) (fill_ct (w := false) (g := 1) (by decide))
  · exact fill_ct (w := true) (g := 0) (by decide)

theorem scalar_ct {F K : Nat} (hF : F ≤ 8) (hK : K < 8) :
    RelCT isa (RR fun σ s => PC σ F K s) (scalar K) (RR fun σ s => PC σ F (K + 1) s) := by
  refine RelCT.seq (R := RR fun σ s => ArgS σ F K s) (relInv (fun σ s _ h => sargs_ok hK h)
    (taintRel [.r12, .r13, .rbx] (fun _ _ h => pc_regs h) (hc := .block []) (by kernel_rfl)))
    (relInv (fun σ s hp h => scall_ok (pre_of hp) hF hK h)
      (RelCT.callEx expandMask_correct expandMask_ct fun s₁ s₂ ⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩ => ?_))
  have hsp : s₁.gpr .rsp = s₂.gpr .rsp := by rw [h₁.pc.rsp, h₂.pc.rsp]; exact hq.2.2.2.2
  refine ⟨_, _, _, _, s_pre (pre_of p₁) hK h₁, s_pre (pre_of p₂) hK h₂, ?_, (scov (pre_of p₁) h₁.pc hK).1, (scov (pre_of p₁) h₁.pc hK).2,
    (scov (pre_of p₂) h₂.pc hK).1, (scov (pre_of p₂) h₂.pc hK).2, hsp⟩
  simp only [emK, State.withRegions_gpr, State.callEntry_rsp,
    ce_gpr' _ (by decide : Reg.rdi ≠ .rsp), ce_gpr' _ (by decide : Reg.rsi ≠ .rsp),
    ce_gpr' _ (by decide : Reg.rdx ≠ .rsp), ce_gpr' _ (by decide : Reg.rcx ≠ .rsp), h₁.rdi, h₂.rdi, h₁.rsi, h₂.rsi,
    h₁.rdx, h₂.rdx, h₁.rcx, h₂.rcx]
  simp only [sd, aP, at', scr, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hsp, and_self]

theorem vector_ct {u : Unpacker} (hu : UnpackY.UnpackerOk u) {F K : Nat} (hF : F ≤ 8) (hK : K < F) :
    RelCT isa (RR fun σ s => PC σ F K s) (vector u K) (RR fun σ s => PC σ F (K + 1) s) := by
  have hK8 : K < 8 := by omega_using [hF, hK]
  refine RelCT.seq (R := RR fun σ s => ArgP σ F K s) (relInv (fun σ s _ h => pargs_ok hK8 h)
    (taintRel [.r12, .r13, .rbx] (fun _ _ h => pc_regs h) (hc := .block []) (by kernel_rfl)))
    (relInv (fun σ s hp h => pcall_ok (pre_of hp) hu hF hK h)
      (RelCT.callEx hu.correct hu.ct fun s₁ s₂ ⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩ => ?_))
  have hsp : s₁.gpr .rsp = s₂.gpr .rsp := by rw [h₁.pc.rsp, h₂.pc.rsp]; exact hq.2.2.2.2
  refine ⟨_, _, _, _, p_pre (pre_of p₁) hK8 h₁, p_pre (pre_of p₂) hK8 h₂, ?_, (pcov (pre_of p₁) h₁.pc hK8).1,
    (pcov (pre_of p₁) h₁.pc hK8).2, (pcov (pre_of p₂) h₂.pc hK8).1, (pcov (pre_of p₂) h₂.pc hK8).2, hsp⟩
  simp only [UnpackY.K, State.withRegions_gpr, State.callEntry_rsp, ce_gpr' _ (by decide : Reg.rdi ≠ .rsp),
    ce_gpr' _ (by decide : Reg.rcx ≠ .rsp), ce_gpr' _ (by decide : Reg.r8 ≠ .rsp), h₁.rdi, h₂.rdi, h₁.rcx, h₂.rcx, h₁.r8, h₂.r8]
  simp only [aP, at', scr, hq.2.1, hq.2.2.1, hq.2.2.2.1, hsp, and_self]

theorem step_ct {w : Option Bool} {u : Unpacker} (hu : UnpackY.UnpackerOk u) {K : Nat} (hK : K < 8) :
    RelCT isa (RR fun σ s => PC σ (nF w) K s) (step w u K) (RR fun σ s => PC σ (nF w) (K + 1) s) := by
  rcases w with _ | w
  · exact scalar_ct (by decide) hK
  · exact vector_ct hu (F := 8) (by decide) hK

theorem steps_ct {w : Option Bool} {u : Unpacker} (hu : UnpackY.UnpackerOk u) : ∀ {n : Nat}, n ≤ 8 →
    RelCT isa (RR fun σ s => PC σ (nF w) 0 s) (steps w u n) (RR fun σ s => PC σ (nF w) n s)
  | 0, _ => relInv (fun _ _ _ h => WP.block_nil h) nil_ct
  | n + 1, hn => RelCT.seq (steps_ct hu (by omega_using [hn])) (step_ct hu hn)

theorem ct {w : Option Bool} {u : Unpacker} (hu : UnpackY.UnpackerOk u) : ConstantTime isa em8K.pre em8K.pub (expandMask8 w u) := by
  refine relStart (Q := fun _ _ => True) (RelCT.seq (relInv (I' := fun σ s => PC σ 0 0 s) (fun σ s hp h => by rw [h]; exact pro_ok (pre_of hp))
    (taintRel [.rdi, .rdx, .rcx] (fun x y ⟨σ₁, σ₂, _, _, hq, h₁, h₂⟩ r hr => ?_) (by taint_decide)))
      (RelCT.seq fills_ct (RelCT.seq (steps_ct hu (by decide)) (taintRel [.r12, .r13, .rbx] (fun _ _ h => pc_regs h) (by taint_decide)))))
  subst h₁ h₂
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  exacts [hq.1, hq.2.2.1, hq.2.2.2.1]

/-! ## The shared contract -/

/-- A state satisfying the precondition. -/
def em8Sat : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x20000 | .rdx => 0x2000 | .rcx => 0x4000 | .rsp => 0x10000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x1000, 528⟩]
  wr := [⟨0x2000, 8192⟩, ⟨0x4000, 7840⟩]

theorem expandMask8_verified {w : Option Bool} {u : Unpacker} (hu : UnpackY.UnpackerOk u)
    (hm : (expandMask8 w u).allInstrs (fun i => !loadsMxcsr i) = true) :
    Verified X86_64.target (expandMask8 w u) (expandMask8Contract X86_64.abi 24) :=
  Verified.of_correct (correct hu hm) (ct hu)
    { pre := by sig_implies_pre [expandMask8Contract, expandMask8Sig, em8K, X86_64.abi, X86_64.argRegs]
      post := by
        intro s s' _ h
        sig_post [expandMask8Contract, expandMask8Sig, em8K, X86_64.abi, X86_64.argRegs]
        exact h
      pub := by
        intro s₁ s₂ _ _ h
        sig_pub [expandMask8Contract, expandMask8Sig, em8K, X86_64.abi, X86_64.argRegs] at h
        obtain ⟨hsp, hdi, hsi, hdx, hcx⟩ := h
        exact ⟨hdi, hsi, hdx, hcx, hsp⟩
      sat := by sig_implies_sat [expandMask8Contract, expandMask8Sig, em8K, X86_64.abi, X86_64.argRegs] [em8Sat] using em8Sat }

end VG.Proof.MlDsa.X86_64.Mask8
