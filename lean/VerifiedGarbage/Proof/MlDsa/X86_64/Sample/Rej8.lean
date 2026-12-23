module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.Rej8
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.Parse
public import VerifiedGarbage.Proof.Sha3.X86_64.X4.Shake34
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejNttShortCT
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.Rej8Contract
import VerifiedGarbage.Proof.MlDsa.Sample.Hash
import VerifiedGarbage.Proof.MlDsa.KeyGen.Mono
import VerifiedGarbage.Proof.MlDsa.Arith.Mem
import VerifiedGarbage.Proof.MlKem.X86_64.FragCall
import VerifiedGarbage.Proof.MlKem.X86_64.ArithOk
import VerifiedGarbage.Proof.MlKem.KPke
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
import VerifiedGarbage.Proof.MlKem.X86_64.Rel
public meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.Rej8
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.Parse
meta import VerifiedGarbage.Proof.Sha3.X86_64.X4.Shake34
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejNttShortCT
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.Rej8Contract
meta import VerifiedGarbage.Proof.MlDsa.Sample.Hash
meta import VerifiedGarbage.Proof.MlDsa.Arith.Mem
meta import VerifiedGarbage.Proof.MlKem.X86_64.FragCall
meta import VerifiedGarbage.Proof.MlKem.X86_64.ArithOk
meta import VerifiedGarbage.Proof.MlKem.KPke
meta import VerifiedGarbage.Proof.MlKem.Mem
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.X86_64.RelCT
meta import VerifiedGarbage.Proof.MlKem.X86_64.Rel

/-!
# ML-DSA on x86-64: `vg_mldsa_rej_ntt_poly8`

After `fills`, the scratch space holds 840 bytes of output of each seed. After
`step K`, polynomial `K` is the seed's `RejNTTPoly` if it has 256 coefficients,
and `r14` records whether the first `K + 1` do (`PC`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Rej8

open VG VG.X86_64
open VG.Impl.MlDsa.X86_64.Sample (rejNTTShort)
open VG.Impl.MlDsa.X86_64.Sample.Rej8
open VG.Impl.Sha3.X86_64.Shake34 (shake34 nS)
open VG.Impl.MlKem.X86_64 (at_)
open VG.Proof.MlKem.X86_64 (Keep relInv taintRel relStart Rel2 pR retR ret_disj24 stk_disj24' ce_bytesAt24 ce_gpr' WP.keep nosp_of
  gprPreserved_of)
open VG.Proof.MlKem.X86_64.S4 (sx_ofNat)
open VG.Proof.MlKem (xofByte bytesAt_frame xof_squeezeFrom_getElem)
open VG.Proof.MlDsa.X86_64.Sample (rnK nil_regs leakBytes_inj)
open VG.Proof.MlDsa.X86_64.Sample.Parse (parK)
open VG.Proof.Sha3.X86_64.Shake34 (shK)
open VG.Proof.MlDsa.Sample (rnFold toPoly rnFold_append rnFold_full rnFold_length_le rejNTT_some rejNTT_none Stored stored_polyIs G_eq G_take G_length)
open VG.Proof.MlDsa.Arith (polyIs_frame)
open VG.Spec.MlDsa (G Zq)
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlDsa (PolyIs poly4 seed4 rejNTT8Contract rejNTT8Sig)

/-- `vg_mldsa_rej_ntt_poly8(seeds = rdi, a = rsi, scratch = rdx) -> eax`, with 24 bytes of stack below `rsp`. -/
def r8K : Contract isa where
  pre s :=
    s.rd = [⟨s.gpr .rdi, 272⟩] ∧ s.wr = [⟨s.gpr .rsi, 8192⟩, ⟨s.gpr .rdx, 9216⟩] ∧
    Region.Disjoint ⟨s.gpr .rdi, 272⟩ ⟨s.gpr .rsi, 8192⟩ ∧ Region.Disjoint ⟨s.gpr .rdi, 272⟩ ⟨s.gpr .rdx, 9216⟩ ∧
    Region.Disjoint ⟨s.gpr .rsi, 8192⟩ ⟨s.gpr .rdx, 9216⟩ ∧
    (retR s).Disjoint ⟨s.gpr .rdi, 272⟩ ∧ (retR s).Disjoint ⟨s.gpr .rsi, 8192⟩ ∧
    (retR s).Disjoint ⟨s.gpr .rdx, 9216⟩ ∧
    (below (s.gpr .rsp) 24).Disjoint ⟨s.gpr .rdi, 272⟩ ∧ (below (s.gpr .rsp) 24).Disjoint ⟨s.gpr .rsi, 8192⟩ ∧
    (below (s.gpr .rsp) 24).Disjoint ⟨s.gpr .rdx, 9216⟩ ∧
    (s.gpr .rsi).toNat + 8192 ≤ 2 ^ 64 ∧ (s.gpr .rdx).toNat + 9216 ≤ 2 ^ 64
  post s s' :=
    (s'.gpr .rax).setWidth 32 =
        (if (List.range 8).all fun k => (rnFold [] (G (seed4 s.mem (s.gpr .rdi) k) 1008)).length == 256 then 1 else 0) ∧
      ∀ k < 8, (rnFold [] (G (seed4 s.mem (s.gpr .rdi) k) 1008)).length = 256 →
        PolyIs s'.mem (poly4 (s.gpr .rsi) k) (toPoly (rnFold [] (G (seed4 s.mem (s.gpr .rdi) k) 1008)))
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧
    s₁.gpr .rsp = s₂.gpr .rsp ∧ bytesAt s₁.mem (s₁.gpr .rdi) 272 = bytesAt s₂.mem (s₂.gpr .rdi) 272

section
variable (σ : State)
abbrev sd : Addr := σ.gpr .rdi
abbrev aP : Addr := σ.gpr .rsi
abbrev scr : Addr := σ.gpr .rdx
/-- Seed `k`. -/
abbrev B (k : Nat) : List Byte := seed4 σ.mem (sd σ) k
abbrev sdR : Region := ⟨sd σ, 272⟩
abbrev aR : Region := ⟨aP σ, 8192⟩
abbrev scrR : Region := ⟨scr σ, 9216⟩
abbrev stkR : Region := below (σ.gpr .rsp) 24
/-- `scratch + off`. -/
abbrev at' (off : Nat) : Addr := scr σ + BitVec.ofNat 64 off
/-- The coefficients of seed `k`. -/
abbrev L (k : Nat) : List Zq := rnFold [] (G (B σ k) 1008)
/-- Whether the first `n` seeds have 256 coefficients. -/
def okN (n : Nat) : Nat := if (List.range n).all fun k => (L σ k).length == 256 then 1 else 0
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
  scr_lt : (scr σ).toNat + 9216 ≤ 2 ^ 64

theorem pre_of {σ : State} (h : r8K.pre σ) : Pre σ :=
  let ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

/-- What holds between the pieces, with the output of `F` seeds in the scratch space and `K` polynomials. -/
structure PC (σ : State) (F K : Nat) (s : State) : Prop where
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  rbx : s.gpr .rbx = scr σ
  r12 : s.gpr .r12 = sd σ
  r13 : s.gpr .r13 = aP σ
  rsp : s.gpr .rsp = σ.gpr .rsp
  rbp : s.gpr .rbp = σ.gpr .rbp
  r15 : s.gpr .r15 = σ.gpr .r15
  saved : ∀ i < 4, s.mem.readW (at' σ (oSave + 8 * i)) 64 = σ.gpr (saved.getD i .rbx)
  frame : Frame [aR σ, scrR σ, stkR σ] σ.mem s.mem
  buf : ∀ k < F, ∀ p < 840, s.mem (at' σ (840 * k + p)) = xofByte (B σ k) p
  r14 : s.gpr .r14 = BitVec.ofNat 64 (okN σ K)
  polys : ∀ k < K, (L σ k).length = 256 → PolyIs s.mem (poly4 (aP σ) k) (toPoly (L σ k))

section
variable {σ : State} (hp : Pre σ)
include hp

omit hp in
/-- `PC` after code that writes no memory and keeps its registers. -/
theorem PC.keep {F K : Nat} {s s' : State} (h : PC σ F K s) (hm : s'.mem = s.mem) {rs : List Reg}
    (hk : Keep rs s s') (hrs : ∀ r ∈ [Reg.rbx, .r12, .r13, .rsp, .rbp, .r15, .r14], r ∉ rs) : PC σ F K s' :=
  ⟨hk.2.1.trans h.rd, hk.2.2.trans h.wr, by rw [hk.gpr (hrs .rbx (by simp)), h.rbx], by rw [hk.gpr (hrs .r12 (by simp)), h.r12],
    by rw [hk.gpr (hrs .r13 (by simp)), h.r13], by rw [hk.gpr (hrs .rsp (by simp)), h.rsp], by rw [hk.gpr (hrs .rbp (by simp)), h.rbp],
    by rw [hk.gpr (hrs .r15 (by simp)), h.r15], by rw [hm]; exact h.saved, by rw [hm]; exact h.frame, by rw [hm]; exact h.buf,
    by rw [hk.gpr (hrs .r14 (by simp)), h.r14], by rw [hm]; exact h.polys⟩

omit hp in
theorem sub_scr {a n : Nat} (h : a + n ≤ 9216) : Region.Sub ⟨at' σ a, n⟩ (scrR σ) := Offset.sub_base _ h

omit hp in
theorem sub_poly {K : Nat} (hK : K < 8) : Region.Sub (pR (poly4 (aP σ) K)) (aR σ) := Offset.sub_base _ (by omega_using [hK])

omit hp in
theorem sub_sd {a n : Nat} (h : a + n ≤ 272) : Region.Sub ⟨sd σ + BitVec.ofNat 64 a, n⟩ (sdR σ) := Offset.sub_base _ h

/-- `PC` after a call that writes `K'` polynomial, the working space and the stack. -/
theorem PC.call {F K : Nat} (hF : F ≤ 8) (hK : K < 8) {s s' : State} (h : PC σ F K s) (hrd : s'.rd = s.rd)
    (hwr : s'.wr = s.wr) (hg : ∀ r ∈ calleeSaved, s'.gpr r = s.gpr r)
    (hf : Frame [pR (poly4 (aP σ) K), ⟨at' σ oWork, 2368⟩, stkR σ] s.mem s'.mem) : PC σ F K s' := by
  have hd : ∀ a n, a + n ≤ 6720 ∨ 9088 ≤ a ∧ a + n ≤ 9216 →
      ∀ r ∈ [pR (poly4 (aP σ) K), ⟨at' σ oWork, 2368⟩, stkR σ], Region.Disjoint ⟨at' σ a, n⟩ r := by
    intro a n han r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (hp.a_scr.symm.sub_left (sub_scr (by omega_using [han]))).sub_right (sub_poly hK)
    · exact Offset.disjoint _ (by simp only [oWork]; omega_using [han]) (by omega_using [han]) (by simp only [oWork]; omega_using [])
    · exact (hp.stk_scr.sub_right (sub_scr (by omega_using [han]))).symm
  refine ⟨hrd.trans h.rd, hwr.trans h.wr, by rw [hg .rbx (by decide), h.rbx], by rw [hg .r12 (by decide), h.r12],
    by rw [hg .r13 (by decide), h.r13], by rw [hg .rsp (by decide), h.rsp], by rw [hg .rbp (by decide), h.rbp],
    by rw [hg .r15 (by decide), h.r15], fun i hi => ?_, h.frame.trans (hf.sub ?_), fun k hk p hp' => ?_,
    by rw [hg .r14 (by decide), h.r14], fun k hk e => ?_⟩
  · rw [hf.readW (Region.contains_self _ _) (hd _ _ (by simp only [oSave]; omega_using [hi])) (by decide)]
    exact h.saved i hi
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨aR σ, by simp, sub_poly hK⟩
    · exact ⟨scrR σ, by simp, sub_scr (by simp only [oWork]; omega_using [])⟩
    · exact ⟨stkR σ, by simp, fun _ h => h⟩
  · rw [← h.buf k hk p hp']
    have := hf.bytes (R := ⟨at' σ (840 * k), 840⟩) (hd _ _ (by omega_using [hk, hF])) (by simp) hp'
    simpa only [at', Offset.add_add] using this
  · refine polyIs_frame hf (fun r hr => ?_) (h.polys k hk e)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact Offset.disjoint (aP σ) (d := 1024 * k) (n := 1024) (e := 1024 * K) (k := 1024) (by omega_using [hk]) (by omega_using [hK, hk])
        (by omega_using [hK])
    · exact (hp.a_scr.sub_left (sub_poly (by omega_using [hK, hk]))).sub_right (sub_scr (by simp only [oWork]; omega_using []))
    · exact (hp.stk_a.sub_right (sub_poly (by omega_using [hK, hk]))).symm

/-! ## The output -/

omit hp in
/-- The first 840 bytes of the output decide, if they suffice. -/
theorem full_eq {k : Nat} (h : (rnFold [] (G (B σ k) 840)).length = 256) : rnFold [] (G (B σ k) 840) = L σ k := by
  have he : G (B σ k) 1008 = G (B σ k) 840 ++ (G (B σ k) 1008).drop 840 := by
    rw [← G_take (B σ k) (d := 840) (d' := 1008) (by decide), List.take_append_drop]
  rw [L, he, rnFold_append _ _ _ (by rw [G_length]), rnFold_full h]

omit hp in
theorem buf_eq {F K k : Nat} {s : State} (h : PC σ F K s) (hk : k < F) : bytesAt s.mem (at' σ (840 * k)) 840 = G (B σ k) 840 := by
  apply List.ext_getElem (by rw [G_length, bytesAt, List.length_map, List.length_range])
  intro i h₁ _
  have hi : i < 840 := by simpa [bytesAt] using h₁
  have e := xof_squeezeFrom_getElem (B σ k) (pos := 0) (d := 840) hi
  rw [Nat.zero_add] at e
  simp only [G_eq, e, bytesAt, List.getElem_map, List.getElem_range, at', Offset.add_add]
  exact h.buf k hk i hi

/-! ## The calls -/

omit hp in
theorem rn_nosp : NoSp rejNTTShort := nosp_of (by decide +kernel)
omit hp in
theorem rn_depth : rejNTTShort.depth = 2 := by decide +kernel
omit hp in
theorem pa_nosp (z : Bool) : NoSp (parse z) := nosp_of (by cases z <;> decide +kernel)
omit hp in
theorem pa_depth (z : Bool) : (parse z).depth = 0 := by cases z <;> decide +kernel
omit hp in
theorem sh_nosp (w : Bool) (o : Impl.Sha3.X86_64.X4R.Order) : NoSp (shake34 w o) := nosp_of (by cases w <;> cases o <;> decide +kernel)
omit hp in
theorem sh_depth (w : Bool) (o : Impl.Sha3.X86_64.X4R.Order) : (shake34 w o).depth = 0 := by cases w <;> cases o <;> decide +kernel

theorem seed_bytes {K : Nat} (hK : K < 8) {m : Mem} (hf : Frame [aR σ, scrR σ, stkR σ] σ.mem m) :
    bytesAt m (sd σ + BitVec.ofNat 64 (34 * K)) 34 = B σ K := by
  rw [bytesAt_frame hf (by simpa using ⟨hp.sd_a.sub_left (sub_sd (by omega_using [hK])),
    hp.sd_scr.sub_left (sub_sd (by omega_using [hK])), (hp.stk_sd.sub_right (sub_sd (by omega_using [hK]))).symm⟩)
    (by decide)]
  rfl

theorem work_lt : (at' σ oWork).toNat + 2048 ≤ 2 ^ 64 := by
  have := hp.scr_lt
  rw [at', Offset.toNat_add_ofNat, Nat.mod_eq_of_lt (show oWork < 2 ^ 64 by decide),
    Nat.mod_eq_of_lt (by simp only [oWork]; omega_using [this])]
  simp only [oWork]; omega_using [this]

omit hp in
theorem below_le {n : Nat} (hn : n ≤ 24) : Region.Sub (below (σ.gpr .rsp) n) (stkR σ) := below_sub hn (by decide)

/-- The arguments of the call of `vg_mldsa_rej_ntt_poly` on seed `K`. -/
structure ArgS (σ : State) (F K : Nat) (s : State) : Prop where
  pc : PC σ F K s
  rdi : s.gpr .rdi = sd σ + BitVec.ofNat 64 (34 * K)
  rsi : s.gpr .rsi = poly4 (aP σ) K
  rdx : s.gpr .rdx = at' σ oWork

/-- After the polynomial. -/
structure Done (σ : State) (F K : Nat) (s : State) : Prop where
  pc : PC σ F K s
  rax : (s.gpr .rax).setWidth 32 = if (L σ K).length = 256 then 1 else 0
  poly : (L σ K).length = 256 → PolyIs s.mem (poly4 (aP σ) K) (toPoly (L σ K))

omit hp in
theorem sargs_ok {F K : Nat} (hK : K < 8) {s : State} (h : PC σ F K s) :
    WP isa (.block [.mov .rdi (.reg .r12), .alu .add .rdi (.imm (BitVec.ofNat 32 (34 * K))),
      .mov .rsi (.reg .r13), .alu .add .rsi (.imm (BitVec.ofNat 32 (1024 * K))), .mov .rdx (.reg .rbx),
      .alu .add .rdx (.imm (BitVec.ofNat 32 oWork))]) s (ArgS σ F K) :=
  WP.mono (WP.keep [.rdi, .rsi, .rdx] (Q := fun s' => s'.mem = s.mem ∧
      s'.gpr .rdi = sd σ + BitVec.ofNat 64 (34 * K) ∧ s'.gpr .rsi = poly4 (aP σ) K ∧ s'.gpr .rdx = at' σ oWork)
    (by xrun [h.r12, h.r13, h.rbx, sx_ofNat (x := 34 * K) (by omega_using [hK]), sx_ofNat (x := 1024 * K) (by omega_using [hK]),
          sx_ofNat (x := oWork) (by decide)]; rfl) rfl)
    fun _ ⟨⟨hm, hdi, hsi, hdx⟩, k⟩ => ⟨h.keep hm k (by decide), hdi, hsi, hdx⟩

/-- The regions of the call. -/
abbrev sRd (σ : State) (K : Nat) : List Region := [⟨sd σ + BitVec.ofNat 64 (34 * K), 34⟩]
abbrev sWr (σ : State) (K : Nat) : List Region := [pR (poly4 (aP σ) K), ⟨at' σ oWork, 2048⟩]

theorem scov {F K : Nat} {s : State} (h : PC σ F K s) (hK : K < 8) :
    Covers (sRd σ K ++ sWr σ K) (s.rd ++ s.wr) ∧ Covers (sWr σ K) s.wr := by
  rw [h.rd, h.wr, hp.rd, hp.wr]
  refine ⟨Covers.of_sub fun r hr => ?_, Covers.of_sub fun r hr => ?_⟩ <;>
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  · rcases hr with rfl | rfl | rfl
    · exact ⟨sdR σ, by simp, 34 * K, rfl, by simp only; omega_using [hK]⟩
    · exact ⟨aR σ, by simp, 1024 * K, rfl, by simp only; omega_using [hK]⟩
    · exact ⟨scrR σ, by simp, oWork, rfl, by simp only [oWork]; omega_using []⟩
  · rcases hr with rfl | rfl
    · exact ⟨aR σ, by simp, 1024 * K, rfl, by simp only; omega_using [hK]⟩
    · exact ⟨scrR σ, by simp, oWork, rfl, by simp only [oWork]; omega_using []⟩

theorem sdk {K : Nat} (hK : K < 8) {s : State} (h : s.gpr .rsp = σ.gpr .rsp) :
    (below (s.gpr .rsp) 24).Disjoint ⟨sd σ + BitVec.ofNat 64 (34 * K), 34⟩ := by
  rw [h]; exact hp.stk_sd.sub_right (sub_sd (by omega_using [hK]))

theorem s_pre {F K : Nat} (hK : K < 8) {s : State} (h : ArgS σ F K s) :
    rnK.pre (s.callEntry.withRegions (sRd σ K) (sWr σ K)) := by
  have hsp : s.gpr .rsp = σ.gpr .rsp := h.pc.rsp
  have kS := sdk hp hK hsp
  have kA : (below (s.gpr .rsp) 24).Disjoint (pR (poly4 (aP σ) K)) := by
    rw [hsp]; exact hp.stk_a.sub_right (sub_poly (σ := σ) hK)
  have kZ : (below (s.gpr .rsp) 24).Disjoint ⟨at' σ oWork, 2048⟩ := by
    rw [hsp]; exact hp.stk_scr.sub_right (sub_scr (by simp only [oWork]; omega_using []))
  simp only [rnK, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr,
    ce_gpr' s (by decide : Reg.rdi ≠ .rsp), ce_gpr' s (by decide : Reg.rsi ≠ .rsp),
    ce_gpr' s (by decide : Reg.rdx ≠ .rsp), h.rdi, h.rsi, h.rdx]
  exact ⟨trivial, trivial,
    (hp.sd_a.sub_left (sub_sd (by omega_using [hK]))).sub_right (sub_poly hK),
    (hp.sd_scr.sub_left (sub_sd (by omega_using [hK]))).sub_right (sub_scr (by simp only [oWork]; omega_using [])),
    (hp.a_scr.sub_left (sub_poly hK)).sub_right (sub_scr (by simp only [oWork]; omega_using [])),
    ret_disj24 s kS, ret_disj24 s kA, ret_disj24 s kZ, stk_disj24' s kS, stk_disj24' s kA, stk_disj24' s kZ, work_lt hp⟩

theorem scall_ok {F K : Nat} (hF : F ≤ 8) (hK : K < 8) {s : State} (h : ArgS σ F K s) :
    WP isa (.call "vg_mldsa_rej_ntt_poly" rejNTTShort) s (Done σ F K) := by
  have hcv := scov hp h.pc hK
  refine WP.call VG.Proof.MlDsa.X86_64.Sample.RejNttShort.correct rn_nosp (by rw [rn_depth]; decide) (s_pre hp hK h) hcv.1 hcv.2
    fun s₃ hrd hwr hcs hf _ ⟨s₃', hm₃, hg₃, hpost⟩ => ?_
  rw [rn_depth, h.pc.rsp] at hf
  have h₃ : PC σ F K s₃ := h.pc.call hp hF hK hrd hwr hcs (hf.sub fun r hr => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl) | rfl
    · exact ⟨_, List.mem_cons_self, fun _ h => h⟩
    · exact ⟨⟨at' σ oWork, 2368⟩, by simp, by simpa using Offset.sub_base (at' σ oWork) (d := 0) (n := 2048) (k := 2368) (by decide)⟩
    · exact ⟨stkR σ, by simp, fun _ h => h⟩)
  simp only [rnK, State.withRegions_gpr, State.withRegions_mem, ce_gpr' s (by decide : Reg.rdi ≠ .rsp),
    ce_gpr' s (by decide : Reg.rsi ≠ .rsp), h.rdi, h.rsi, hm₃, ce_bytesAt24 s (n := 34) (by decide) (sdk hp hK h.pc.rsp),
    seed_bytes hp hK h.pc.frame] at hpost
  rw [hg₃ .rax (by decide)] at hpost
  exact ⟨h₃, hpost.1, hpost.2⟩

theorem scalar_ok {F K : Nat} (hF : F ≤ 8) (hK : K < 8) {s : State} (h : PC σ F K s) : WP isa (scalar K) s (Done σ F K) :=
  WP.seq (WP.mono (sargs_ok hK h) fun _ h' => scall_ok hp hF hK h')

/-! ## A group of candidates at a time -/

/-- The arguments of `parse` for seed `K`. -/
structure ArgP (σ : State) (F K : Nat) (s : State) : Prop where
  pc : PC σ F K s
  rdi : s.gpr .rdi = at' σ (840 * K)
  rsi : s.gpr .rsi = poly4 (aP σ) K

/-- After `parse`. -/
structure Parsed (σ : State) (F K : Nat) (s : State) : Prop where
  pc : PC σ F K s
  rax : (s.gpr .rax).setWidth 32 = if (rnFold [] (G (B σ K) 840)).length = 256 then 1 else 0
  poly : Stored s.mem (poly4 (aP σ) K) (rnFold [] (G (B σ K) 840))

omit hp in
theorem pargs_ok {F K : Nat} (hK : K < 8) {s : State} (h : PC σ F K s) :
    WP isa (.block [.mov .rdi (.reg .rbx), .alu .add .rdi (.imm (BitVec.ofNat 32 (840 * K))),
      .mov .rsi (.reg .r13), .alu .add .rsi (.imm (BitVec.ofNat 32 (1024 * K)))]) s (ArgP σ F K) :=
  WP.mono (WP.keep [.rdi, .rsi] (Q := fun s' => s'.mem = s.mem ∧
      s'.gpr .rdi = at' σ (840 * K) ∧ s'.gpr .rsi = poly4 (aP σ) K)
    (by xrun [h.r13, h.rbx, sx_ofNat (x := 840 * K) (by omega_using [hK]), sx_ofNat (x := 1024 * K) (by omega_using [hK])]
        rfl) rfl)
    fun _ ⟨⟨hm, hdi, hsi⟩, k⟩ => ⟨h.keep hm k (by decide), hdi, hsi⟩

abbrev pRd (σ : State) (K : Nat) : List Region := [⟨at' σ (840 * K), 840⟩]
abbrev pWr (σ : State) (K : Nat) : List Region := [pR (poly4 (aP σ) K)]

theorem pcov {F K : Nat} {s : State} (h : PC σ F K s) (hK : K < 8) :
    Covers (pRd σ K ++ pWr σ K) (s.rd ++ s.wr) ∧ Covers (pWr σ K) s.wr := by
  rw [h.rd, h.wr, hp.rd, hp.wr]
  refine ⟨Covers.of_sub fun r hr => ?_, Covers.of_sub fun r hr => ?_⟩ <;>
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  · rcases hr with rfl | rfl
    · exact ⟨scrR σ, by simp, 840 * K, rfl, by simp only; omega_using [hK]⟩
    · exact ⟨aR σ, by simp, 1024 * K, rfl, by simp only; omega_using [hK]⟩
  · subst hr
    exact ⟨aR σ, by simp, 1024 * K, rfl, by simp only; omega_using [hK]⟩

theorem p_pre {F K : Nat} (hK : K < 8) {s : State} (h : ArgP σ F K s) :
    parK.pre (s.callEntry.withRegions (pRd σ K) (pWr σ K)) := by
  have kA : (below (s.gpr .rsp) 24).Disjoint (pR (poly4 (aP σ) K)) := by
    rw [h.pc.rsp]; exact hp.stk_a.sub_right (sub_poly (σ := σ) hK)
  simp only [parK, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr,
    ce_gpr' s (by decide : Reg.rdi ≠ .rsp), ce_gpr' s (by decide : Reg.rsi ≠ .rsp), h.rdi, h.rsi]
  exact ⟨trivial, trivial, (hp.a_scr.symm.sub_left (sub_scr (by omega_using [hK]))).sub_right (sub_poly hK), ret_disj24 s kA⟩

theorem pbytes {F K : Nat} (hK : K < 8) (hF : K < F) {s : State} (h : PC σ F K s) :
    bytesAt s.callEntry.mem (at' σ (840 * K)) 840 = G (B σ K) 840 := by
  rw [ce_bytesAt24 s (by decide) (by rw [h.rsp]; exact hp.stk_scr.sub_right (sub_scr (by omega_using [hK]))), buf_eq h hF]

theorem pcall_ok {z : Bool} {F K : Nat} (hF : F ≤ 8) (hK : K < F) {s : State} (h : ArgP σ F K s) :
    WP isa (.call (bif z then "vg_mldsa_rej_ntt_parse_avx512" else "vg_mldsa_rej_ntt_parse") (parse z)) s (Parsed σ F K) := by
  have hK8 : K < 8 := by omega_using [hF, hK]
  have hcv := pcov hp h.pc hK8
  refine WP.call (VG.Proof.MlDsa.X86_64.Sample.Parse.correct z) (pa_nosp z) (by rw [pa_depth]; decide) (p_pre hp hK8 h) hcv.1 hcv.2
    fun s₃ hrd hwr hcs hf _ ⟨s₃', hm₃, hg₃, hpost⟩ => ?_
  rw [pa_depth, h.pc.rsp] at hf
  have h₃ : PC σ F K s₃ := h.pc.call hp hF hK8 hrd hwr hcs (hf.sub fun r hr => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_cons_self, fun _ h => h⟩
    · exact ⟨stkR σ, by simp, below_le (by decide)⟩)
  simp only [parK, State.withRegions_gpr, State.withRegions_mem, ce_gpr' s (by decide : Reg.rdi ≠ .rsp),
    ce_gpr' s (by decide : Reg.rsi ≠ .rsp), h.rdi, h.rsi, hm₃, pbytes hp hK8 hK h.pc] at hpost
  rw [hg₃ .rax (by decide)] at hpost
  exact ⟨h₃, hpost.1, hpost.2⟩

/-- After the comparison of the result with 0. -/
structure Cmp (σ : State) (F K : Nat) (s : State) : Prop where
  par : Parsed σ F K s
  zf : s.zf = some (decide ((rnFold [] (G (B σ K) 840)).length ≠ 256))

omit hp in
theorem cmp_ok {F K : Nat} {s : State} (h : Parsed σ F K s) : WP isa (.block [.alu32 .cmp .rax (.imm 0)]) s (Cmp σ F K) := by
  refine WP.mono (Q := fun s' : State => s'.mem = s.mem ∧ s'.zf = some ((s.gpr .rax).setWidth 32 - 0 == 0) ∧ s'.gpr = s.gpr ∧
    s'.rd = s.rd ∧ s'.wr = s.wr) (by xrun) fun s' ⟨hm, hz, hg, hr, hw⟩ =>
      ⟨⟨h.pc.keep hm (rs := []) ⟨fun r _ => by rw [hg], hr, hw⟩ (by decide), by rw [hg]; exact h.rax, by rw [hm]; exact h.poly⟩, ?_⟩
  rw [hz, h.rax]
  split <;> rename_i e <;> simp [e]

theorem vector_ok {z : Bool} {F K : Nat} (hF : F ≤ 8) (hK : K < F) {s : State} (h : PC σ F K s) : WP isa (vector z K) s (Done σ F K) := by
  have hK8 : K < 8 := by omega_using [hF, hK]
  refine WP.seq (WP.mono (pargs_ok hK8 h) fun _ h₁ => WP.seq (WP.mono (pcall_ok hp hF hK h₁) fun _ h₂ =>
    WP.seq (WP.mono (cmp_ok h₂) fun s₃ h₃ => ?_)))
  refine WP.ite _ h₃.zf (fun _ => scalar_ok hp hF hK8 h₃.par.pc) fun e => WP.block_nil ?_
  have e' : (rnFold [] (G (B σ K) 840)).length = 256 := by simpa using e
  have hf := full_eq e'
  exact ⟨h₃.par.pc, by rw [h₃.par.rax, hf], fun _ => by rw [← hf]; exact stored_polyIs h₃.par.poly e'⟩

/-! ## Every seed -/

omit hp in
theorem okN_succ (K : Nat) : BitVec.setWidth 64 ((BitVec.ofNat 64 (okN σ K)).setWidth 32 &&&
    (if (L σ K).length = 256 then 1 else 0)) = BitVec.ofNat 64 (okN σ (K + 1)) := by
  simp only [okN, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
  by_cases e : (L σ K).length = 256
  · rw [ite_eq_left e, show ((L σ K).length == 256) = true by simpa using e]
    cases (List.range K).all fun k => (L σ k).length == 256 <;> rfl
  · rw [ite_eq_right e, show ((L σ K).length == 256) = false by simpa using e]
    cases (List.range K).all fun k => (L σ k).length == 256 <;> rfl

omit hp in
theorem and_ok {F K : Nat} {s : State} (h : Done σ F K s) : WP isa (.block [.alu32 .and .r14 (.reg .rax)]) s (PC σ F (K + 1)) := by
  refine WP.mono (WP.keep [.r14] (Q := fun s' : State => s'.gpr .r14 =
    BitVec.setWidth 64 ((s.gpr .r14).setWidth 32 &&& (s.gpr .rax).setWidth 32) ∧ s'.mem = s.mem) (by xrun) (by decide))
      fun s₄ ⟨⟨h14, hm⟩, k⟩ => ?_
  have a := h.pc
  refine ⟨k.2.1.trans a.rd, k.2.2.trans a.wr, by rw [k.gpr (by decide), a.rbx], by rw [k.gpr (by decide), a.r12],
    by rw [k.gpr (by decide), a.r13], by rw [k.gpr (by decide), a.rsp], by rw [k.gpr (by decide), a.rbp],
    by rw [k.gpr (by decide), a.r15], by rw [hm]; exact a.saved, by rw [hm]; exact a.frame, by rw [hm]; exact a.buf,
    by rw [h14, a.r14, h.rax, okN_succ], fun k hk e => ?_⟩
  rw [hm]
  by_cases ek : k = K
  · subst ek; exact h.poly e
  · exact a.polys k (by omega_using [hk, ek]) e

/-- How many seeds' output `fills` writes. -/
abbrev nF : Option Bool → Nat := fun w => if w.isSome then 8 else 0

omit hp in
theorem nF_le (w : Option Bool) : nF w ≤ 8 := by rcases w with _ | _ | _ <;> decide

theorem step_ok {w : Option Bool} {K : Nat} (hK : K < 8) {s : State} (h : PC σ (nF w) K s) :
    WP isa (step w K) s (PC σ (nF w) (K + 1)) := by
  refine WP.seq (WP.mono (Q := Done σ (nF w) K) ?_ fun _ h' => and_ok h')
  rcases w with _ | w
  · exact scalar_ok hp (by decide) hK h
  · exact vector_ok hp (F := 8) (by decide) hK h

theorem steps_ok {w : Option Bool} : ∀ {n : Nat}, n ≤ 8 → ∀ {s : State}, PC σ (nF w) 0 s →
    WP isa (steps w n) s (PC σ (nF w) n)
  | 0, _, _, h => WP.block_nil h
  | n + 1, hn, _, h => WP.seq (WP.mono (steps_ok (by omega_using [hn]) h) fun _ h' => step_ok hp hn h')

/-! ## Filling the output -/

/-- The arguments of `shake34 w` for the seeds from `4 g` on. -/
structure ArgF (σ : State) (g : Nat) (s : State) : Prop where
  pc : PC σ (4 * g) 0 s
  rdi : s.gpr .rdi = sd σ + BitVec.ofNat 64 (136 * g)
  rsi : s.gpr .rsi = at' σ (3360 * g)
  rdx : s.gpr .rdx = at' σ oWork

omit hp in
theorem fargs_ok {g : Nat} (hg : g < 2) {s : State} (h : PC σ (4 * g) 0 s) :
    WP isa (.block [.mov .rdi (.reg .r12), .alu .add .rdi (.imm (BitVec.ofNat 32 (136 * g))), .mov .rsi (.reg .rbx),
      .alu .add .rsi (.imm (BitVec.ofNat 32 (3360 * g))), .mov .rdx (.reg .rbx), .alu .add .rdx (.imm (BitVec.ofNat 32 oWork))])
      s (ArgF σ g) :=
  WP.mono (WP.keep [.rdi, .rsi, .rdx] (Q := fun s' => s'.mem = s.mem ∧
      s'.gpr .rdi = sd σ + BitVec.ofNat 64 (136 * g) ∧ s'.gpr .rsi = at' σ (3360 * g) ∧ s'.gpr .rdx = at' σ oWork)
    (by xrun [h.r12, h.rbx, sx_ofNat (x := 136 * g) (by omega_using [hg]), sx_ofNat (x := 3360 * g) (by omega_using [hg]),
          sx_ofNat (x := oWork) (by decide)]) rfl)
    fun _ ⟨⟨hm, hdi, hsi, hdx⟩, k⟩ => ⟨h.keep hm k (by decide), hdi, hsi, hdx⟩

abbrev fRd (σ : State) (w : Bool) (g : Nat) : List Region := [⟨sd σ + BitVec.ofNat 64 (136 * g), 34 * nS w⟩]
abbrev fWr (σ : State) (w : Bool) (g : Nat) : List Region := [⟨at' σ (3360 * g), 840 * nS w⟩, ⟨at' σ oWork, 2368⟩]

theorem fcov {w : Bool} {g : Nat} {s : State} (h : PC σ (4 * g) 0 s) (hg : 4 * g + nS w ≤ 8) :
    Covers (fRd σ w g ++ fWr σ w g) (s.rd ++ s.wr) ∧ Covers (fWr σ w g) s.wr := by
  rw [h.rd, h.wr, hp.rd, hp.wr]
  refine ⟨Covers.of_sub fun r hr => ?_, Covers.of_sub fun r hr => ?_⟩ <;>
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  · rcases hr with rfl | rfl | rfl
    · exact ⟨sdR σ, by simp, 136 * g, rfl, by simp only; omega_using [hg]⟩
    · exact ⟨scrR σ, by simp, 3360 * g, rfl, by simp only; omega_using [hg]⟩
    · exact ⟨scrR σ, by simp, oWork, rfl, by simp only [oWork]; omega_using []⟩
  · rcases hr with rfl | rfl
    · exact ⟨scrR σ, by simp, 3360 * g, rfl, by simp only; omega_using [hg]⟩
    · exact ⟨scrR σ, by simp, oWork, rfl, by simp only [oWork]; omega_using []⟩

theorem f_pre {w : Bool} {g : Nat} {s : State} (h : ArgF σ g s) (hg : 4 * g + nS w ≤ 8) :
    (shK w).pre (s.callEntry.withRegions (fRd σ w g) (fWr σ w g)) := by
  have kO : (below (s.gpr .rsp) 24).Disjoint ⟨at' σ (3360 * g), 840 * nS w⟩ := by
    rw [h.pc.rsp]; exact hp.stk_scr.sub_right (sub_scr (by omega_using [hg]))
  have kW : (below (s.gpr .rsp) 24).Disjoint ⟨at' σ oWork, 2368⟩ := by
    rw [h.pc.rsp]; exact hp.stk_scr.sub_right (sub_scr (by decide))
  simp only [shK, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr,
    ce_gpr' s (by decide : Reg.rdi ≠ .rsp), ce_gpr' s (by decide : Reg.rsi ≠ .rsp),
    ce_gpr' s (by decide : Reg.rdx ≠ .rsp), h.rdi, h.rsi, h.rdx]
  exact ⟨trivial, trivial, (hp.sd_scr.sub_left (sub_sd (by omega_using [hg]))).sub_right (sub_scr (by omega_using [hg])),
    (hp.sd_scr.sub_left (sub_sd (by omega_using [hg]))).sub_right (sub_scr (by decide)),
    Offset.disjoint _ (.inl (by simp only [oWork]; omega_using [hg])) (by omega_using [hg]) (by decide), ret_disj24 s kO, ret_disj24 s kW⟩

theorem fcall_ok {o : Impl.Sha3.X86_64.X4R.Order} {w : Bool} {n : String} {g : Nat} (hg : 4 * g + nS w ≤ 8) {s : State} (h : ArgF σ g s) :
    WP isa (.call n (shake34 w o)) s (PC σ (4 * g + nS w) 0) := by
  have hcv := fcov hp h.pc hg
  refine WP.call VG.Proof.Sha3.X86_64.Shake34.correct (sh_nosp w o) (by rw [sh_depth]; decide) (f_pre hp h hg) hcv.1 hcv.2
    fun s₃ hrd hwr hcs hf _ ⟨s₃', hm₃, hg₃, hpost⟩ => ?_
  rw [sh_depth, h.pc.rsp] at hf
  have hsub : Frame [scrR σ, stkR σ] s.mem s₃.mem := hf.sub fun r hr => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl) | rfl
    · exact ⟨scrR σ, by simp, sub_scr (by omega_using [hg])⟩
    · exact ⟨scrR σ, by simp, sub_scr (by decide)⟩
    · exact ⟨stkR σ, by simp, below_le (by decide)⟩
  have hd : ∀ a n, a + n ≤ 3360 * g ∨ 9088 ≤ a ∧ a + n ≤ 9216 →
      ∀ r ∈ fWr σ w g ++ [below (σ.gpr .rsp) (8 * (0 + 1))], Region.Disjoint ⟨at' σ a, n⟩ r := by
    intro a n han r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl) | rfl
    · exact Offset.disjoint _ (by omega_using [han, hg]) (by omega_using [han, hg]) (by omega_using [hg])
    · exact Offset.disjoint _ (by simp only [oWork]; omega_using [han, hg]) (by omega_using [han, hg]) (by decide)
    · exact ((hp.stk_scr.sub_right (sub_scr (by omega_using [han, hg]))).symm).sub_right (below_le (by decide))
  have a := h.pc
  refine ⟨hrd.trans a.rd, hwr.trans a.wr, by rw [hcs .rbx (by decide), a.rbx], by rw [hcs .r12 (by decide), a.r12],
    by rw [hcs .r13 (by decide), a.r13], by rw [hcs .rsp (by decide), a.rsp], by rw [hcs .rbp (by decide), a.rbp],
    by rw [hcs .r15 (by decide), a.r15], fun i hi => ?_, a.frame.trans (hsub.sub fun r hr => ⟨r, by simp_all, fun _ h => h⟩),
    fun k hk p hp' => ?_, by rw [hcs .r14 (by decide), a.r14], fun k hk => absurd hk (by omega_using [])⟩
  · rw [hf.readW (Region.contains_self _ _) (hd _ _ (by simp only [oSave]; omega_using [hi])) (by decide)]
    exact a.saved i hi
  · by_cases hk' : k < 4 * g
    · rw [← a.buf k hk' p hp']
      have := hf.bytes (R := ⟨at' σ (840 * k), 840⟩) (hd _ _ (by omega_using [hk'])) (by simp) hp'
      simpa only [at', Offset.add_add] using this
    · obtain ⟨j, rfl⟩ : ∃ j, k = 4 * g + j := ⟨k - 4 * g, by omega_using [hk']⟩
      have e := hpost j (by omega_using [hk]) p hp'
      simp only [State.withRegions_gpr, State.withRegions_mem, ce_gpr' s (by decide : Reg.rdi ≠ .rsp),
        ce_gpr' s (by decide : Reg.rsi ≠ .rsp), h.rdi, h.rsi, hm₃, at', Offset.add_add] at e
      rw [show 136 * g + 34 * j = 34 * (4 * g + j) by omega_using [], show 3360 * g + (840 * j + p) = 840 * (4 * g + j) + p by omega_using [],
        ce_bytesAt24 s (n := 34) (by decide) (sdk hp (by omega_using [hk, hg]) a.rsp), seed_bytes hp (by omega_using [hk, hg]) a.frame] at e
      exact e

theorem fill_ok {o : Impl.Sha3.X86_64.X4R.Order} {w : Bool} {g : Nat} (hg : 4 * g + nS w ≤ 8) {s : State} (h : PC σ (4 * g) 0 s) :
    WP isa (fill w g o) s (PC σ (4 * g + nS w) 0) :=
  WP.seq (WP.mono (fargs_ok (by cases w <;> simp only [nS, Bool.cond_true, Bool.cond_false] at hg <;> omega_using [hg]) h) fun _ h' => fcall_ok hp hg h')

theorem fills_ok {o : Impl.Sha3.X86_64.X4R.Order} {w : Option Bool} {s : State} (h : PC σ 0 0 s) : WP isa (fills o w) s (PC σ (nF w) 0) := by
  rcases w with _ | _ | _
  · exact WP.block_nil h
  · exact WP.seq (WP.mono (fill_ok hp (w := false) (g := 0) (by decide) h) fun _ h' => fill_ok hp (w := false) (g := 1) (by decide) h')
  · exact fill_ok hp (w := true) (g := 0) (by decide) h

/-! ## The function -/

theorem in_scr {a n : Nat} (h : a + n ≤ 9216) : InRegions σ.wr (at' σ a) n := by
  rw [hp.wr]; exact ⟨scrR σ, by simp, Offset.contains_base _ h (by omega_using [h])⟩

theorem pro_ok : WP isa (.block pro) σ (PC σ 0 0) := by
  rw [show pro = [.store (at_ .rdx 9088) .rbx, .store (at_ .rdx 9096) .r12, .store (at_ .rdx 9104) .r13,
    .store (at_ .rdx 9112) .r14, .mov .rbx (.reg .rdx), .mov .r12 (.reg .rdi), .mov .r13 (.reg .rsi), .mov32 .r14 (.imm 1)] from rfl]
  refine WP.mono (WP.keep [.rbx, .r12, .r13, .r14] (Q := fun s =>
      s.mem = (((σ.mem.writeW (at' σ 9088) (σ.gpr .rbx)).writeW (at' σ 9096) (σ.gpr .r12)).writeW (at' σ 9104)
          (σ.gpr .r13)).writeW (at' σ 9112) (σ.gpr .r14) ∧
        s.gpr .rbx = scr σ ∧ s.gpr .r12 = sd σ ∧ s.gpr .r13 = aP σ ∧ s.gpr .r14 = 1)
    (by xrun [in_scr hp (a := 9088) (n := 8) (by omega_using []), in_scr hp (a := 9096) (n := 8) (by omega_using []),
      in_scr hp (a := 9104) (n := 8) (by omega_using []), in_scr hp (a := 9112) (n := 8) (by omega_using [])])
    (by decide)) fun s1 ⟨⟨hm1, hbx, h12, h13, h14⟩, k1⟩ => ⟨k1.2.1, k1.2.2, hbx, h12, h13,
      k1.gpr (by decide), k1.gpr (by decide), k1.gpr (by decide), fun i hi => ?_, ?_, fun k hk => absurd hk (by omega_using []),
      by rw [h14]; rfl, fun k hk => absurd hk (by omega_using [])⟩
  · rw [hm1]
    rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      simp (disch := omega_using []) only [oSave, Mem.readW_writeW_self64, VG.Proof.MlKem.X86_64.S4.rd64_off, Nat.reduceMul, Nat.reduceAdd] <;> rfl
  · rw [hm1]
    have hin : ∀ a, a + 8 ≤ 9216 → (scrR σ).Contains (at' σ a) (64 / 8) := fun a ha =>
      Offset.contains_base _ (by omega_using [ha]) (by omega_using [ha])
    exact (((((Frame.refl _ _).writeW (by simp) _ (hin 9088 (by omega_using []))).writeW (by simp) _
      (hin 9096 (by omega_using []))).writeW (by simp) _ (hin 9104 (by omega_using []))).writeW (by simp) _
      (hin 9112 (by omega_using [])))

theorem epi_ok {F : Nat} {s : State} (h : PC σ F 8 s) : WP isa (.block epi) s fun s' => r8K.post σ s' ∧ gprPreserved σ s' := by
  have hin : ∀ a, a + 8 ≤ 9216 → InRegions (s.rd ++ s.wr) (at' σ a) 8 := fun a ha => by
    rw [h.rd, h.wr, hp.rd]
    obtain ⟨r, hr, hc⟩ := in_scr hp (a := a) (n := 8) ha
    exact ⟨r, List.mem_append_right _ hr, hc⟩
  rw [show epi = [.mov .rax (.reg .r14), .mov .rdx (.reg .rbx), .mov .rbx (.mem (at_ .rdx 9088)), .mov .r12 (.mem (at_ .rdx 9096)),
    .mov .r13 (.mem (at_ .rdx 9104)), .mov .r14 (.mem (at_ .rdx 9112))] from rfl]
  refine WP.mono (WP.keep [.rax, .rdx, .r14, .r13, .r12, .rbx] (Q := fun s' => s'.mem = s.mem ∧
      s'.gpr .rax = s.gpr .r14 ∧
      s'.gpr .r14 = s.mem.readW (at' σ 9112) 64 ∧ s'.gpr .r13 = s.mem.readW (at' σ 9104) 64 ∧
      s'.gpr .r12 = s.mem.readW (at' σ 9096) 64 ∧ s'.gpr .rbx = s.mem.readW (at' σ 9088) 64)
    (by xrun [hin 9088 (by decide), hin 9096 (by decide), hin 9104 (by decide), hin 9112 (by decide), h.rbx])
    (by decide)) fun s' ⟨⟨hm, hax, h14, h13, h12, hbx⟩, k⟩ => ?_
  refine ⟨⟨?_, fun k hk e => ?_⟩, fun r hr => ?_, ?_⟩
  · rw [hax, h.r14, okN]
    split <;> rfl
  · rw [hm]; exact h.polys k hk e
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

theorem correct {o : Impl.Sha3.X86_64.X4R.Order} {w : Option Bool} (σ : State) (hs : r8K.pre σ) :
    ∃ t s', Exec isa (rej8 w o) σ t s' ∧ abiPreserved σ s' ∧ r8K.post σ s' := by
  have hp := pre_of hs
  obtain ⟨t, s', he, hF⟩ := WP.seq (WP.mono (pro_ok hp) fun _ h₀ => WP.seq (WP.mono (fills_ok hp (w := w) h₀) fun _ h₁ =>
    WP.seq (WP.mono (steps_ok hp (by decide) h₁) fun _ h₂ => epi_ok hp h₂)))
  exact ⟨t, s', he, abiPreserved_of_exec (by rcases w with _ | _ | _ <;> cases o <;> decide +kernel) he hF.2, hF.1⟩

/-! ## Constant time -/

/-- Two runs, each in `I` from its entry state. -/
abbrev RR (I : State → State → Prop) := Rel2 r8K.pre r8K.pub I

theorem pub_B {σ₁ σ₂ : State} (h : r8K.pub σ₁ σ₂) {k : Nat} (hk : k < 8) : B σ₁ k = B σ₂ k := by
  simp only [B, seed4]
  rw [← VG.Proof.MlKem.bytesAt_slice σ₁.mem (sd σ₁) (show 34 * k + 34 ≤ 272 by omega_using [hk]),
    ← VG.Proof.MlKem.bytesAt_slice σ₂.mem (sd σ₂) (show 34 * k + 34 ≤ 272 by omega_using [hk]), h.2.2.2.2]

/-- The registers that hold the pointers agree. -/
theorem pc_regs {F K : Nat} {x y : State} (h : RR (fun σ s => PC σ F K s) x y) : ∀ r ∈ [Reg.r12, .r13, .rbx], x.gpr r = y.gpr r := by
  obtain ⟨σ₁, σ₂, _, _, hq, h₁, h₂⟩ := h
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · rw [h₁.r12, h₂.r12]; exact hq.1
  · rw [h₁.r13, h₂.r13]; exact hq.2.1
  · rw [h₁.rbx, h₂.rbx]; exact hq.2.2.1

theorem nil_ct {P : State → State → Prop} : RelCT isa P (.block []) fun _ _ => True := taintRel [] nil_regs (by taint_decide)

theorem fill_ct {o : Impl.Sha3.X86_64.X4R.Order} {w : Bool} {g : Nat} (hg : 4 * g + nS w ≤ 8) :
    RelCT isa (RR fun σ s => PC σ (4 * g) 0 s) (fill w g o) (RR fun σ s => PC σ (4 * g + nS w) 0 s) := by
  refine RelCT.seq (R := RR fun σ s => ArgF σ g s) (relInv (fun σ s _ h => fargs_ok (by cases w <;> simp only [nS, Bool.cond_true, Bool.cond_false] at hg <;> omega_using [hg]) h)
    (taintRel [.r12, .r13, .rbx] (fun _ _ h => pc_regs h) (hc := .block []) (by kernel_rfl))) (relInv (fun σ s hp h => fcall_ok (pre_of hp) hg h)
      (RelCT.callEx VG.Proof.Sha3.X86_64.Shake34.correct VG.Proof.Sha3.X86_64.Shake34.ct fun s₁ s₂ ⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩ => ?_))
  have hsp : s₁.gpr .rsp = s₂.gpr .rsp := by rw [h₁.pc.rsp, h₂.pc.rsp]; exact hq.2.2.2.1
  refine ⟨_, _, _, _, f_pre (pre_of p₁) h₁ hg, f_pre (pre_of p₂) h₂ hg, ?_, (fcov (pre_of p₁) h₁.pc hg).1, (fcov (pre_of p₁) h₁.pc hg).2,
    (fcov (pre_of p₂) h₂.pc hg).1, (fcov (pre_of p₂) h₂.pc hg).2, hsp⟩
  simp only [shK, State.withRegions_gpr, State.callEntry_rsp,
    ce_gpr' _ (by decide : Reg.rdi ≠ .rsp), ce_gpr' _ (by decide : Reg.rsi ≠ .rsp),
    ce_gpr' _ (by decide : Reg.rdx ≠ .rsp), h₁.rdi, h₂.rdi, h₁.rsi, h₂.rsi, h₁.rdx, h₂.rdx]
  simp only [hq.1, hq.2.2.1, sd, at', scr, hsp, and_self]

theorem fills_ct {o : Impl.Sha3.X86_64.X4R.Order} {w : Option Bool} : RelCT isa (RR fun σ s => PC σ 0 0 s) (fills o w) (RR fun σ s => PC σ (nF w) 0 s) := by
  rcases w with _ | _ | _
  · exact relInv (fun σ s _ h => WP.block_nil h) nil_ct
  · exact RelCT.seq (fill_ct (w := false) (g := 0) (by decide)) (fill_ct (w := false) (g := 1) (by decide))
  · exact fill_ct (w := true) (g := 0) (by decide)

theorem scalar_ct {F K : Nat} (hF : F ≤ 8) (hK : K < 8) : RelCT isa (RR fun σ s => PC σ F K s) (scalar K) (RR fun σ s => Done σ F K s) := by
  refine RelCT.seq (R := RR fun σ s => ArgS σ F K s) (relInv (fun σ s _ h => sargs_ok hK h) (taintRel [.r12, .r13, .rbx] (fun _ _ h => pc_regs h) (hc := .block []) (by kernel_rfl)))
    (relInv (fun σ s hp h => scall_ok (pre_of hp) hF hK h)
      (RelCT.callEx VG.Proof.MlDsa.X86_64.Sample.RejNttShort.correct VG.Proof.MlDsa.X86_64.Sample.RejNttShort.ct
        fun s₁ s₂ ⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩ => ?_))
  have hsp : s₁.gpr .rsp = s₂.gpr .rsp := by rw [h₁.pc.rsp, h₂.pc.rsp]; exact hq.2.2.2.1
  refine ⟨_, _, _, _, s_pre (pre_of p₁) hK h₁, s_pre (pre_of p₂) hK h₂, ?_, (scov (pre_of p₁) h₁.pc hK).1, (scov (pre_of p₁) h₁.pc hK).2,
    (scov (pre_of p₂) h₂.pc hK).1, (scov (pre_of p₂) h₂.pc hK).2, hsp⟩
  simp only [rnK, State.withRegions_gpr, State.withRegions_mem, State.callEntry_rsp,
    ce_gpr' _ (by decide : Reg.rdi ≠ .rsp), ce_gpr' _ (by decide : Reg.rsi ≠ .rsp),
    ce_gpr' _ (by decide : Reg.rdx ≠ .rsp), h₁.rdi, h₂.rdi, h₁.rsi, h₂.rsi, h₁.rdx, h₂.rdx]
  rw [ce_bytesAt24 s₁ (n := 34) (by decide) (sdk (pre_of p₁) hK h₁.pc.rsp), ce_bytesAt24 s₂ (n := 34) (by decide) (sdk (pre_of p₂) hK h₂.pc.rsp),
    seed_bytes (pre_of p₁) hK h₁.pc.frame, seed_bytes (pre_of p₂) hK h₂.pc.frame, pub_B hq hK]
  simp only [hq.1, hq.2.1, hq.2.2.1, sd, aP, at', scr, hsp, and_self]

theorem vector_ct {z : Bool} {F K : Nat} (hF : F ≤ 8) (hK : K < F) : RelCT isa (RR fun σ s => PC σ F K s) (vector z K) fun _ _ => True := by
  have hK8 : K < 8 := by omega_using [hF, hK]
  refine RelCT.seq (R := RR fun σ s => ArgP σ F K s) (relInv (fun σ s _ h => pargs_ok hK8 h) (taintRel [.r12, .r13, .rbx] (fun _ _ h => pc_regs h) (hc := .block []) (by kernel_rfl)))
    (RelCT.seq (R := RR fun σ s => Parsed σ F K s) (relInv (fun σ s hp h => pcall_ok (pre_of hp) hF hK h)
      (RelCT.callEx (VG.Proof.MlDsa.X86_64.Sample.Parse.correct z) (VG.Proof.MlDsa.X86_64.Sample.Parse.ct z)
        fun s₁ s₂ ⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩ => ?_))
      (RelCT.seq (relInv (I' := fun σ s => Cmp σ F K s) (fun _ _ _ h => cmp_ok h) (taintRel [] nil_regs (by taint_decide)))
        (RelCT.ite ?_ ?_ (taintRel [] nil_regs (by taint_decide)))))
  · intro x y ⟨σ₁, σ₂, _, _, hq, h₁, h₂⟩
    show x.zf = y.zf
    rw [h₁.zf, h₂.zf, pub_B hq hK8]
  · exact RelCT.mono (scalar_ct hF hK8) (fun x y ⟨⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩, _⟩ => ⟨σ₁, σ₂, p₁, p₂, hq, h₁.par.pc, h₂.par.pc⟩) fun _ _ _ => trivial
  · have hsp : s₁.gpr .rsp = s₂.gpr .rsp := by rw [h₁.pc.rsp, h₂.pc.rsp]; exact hq.2.2.2.1
    refine ⟨_, _, _, _, p_pre (pre_of p₁) hK8 h₁, p_pre (pre_of p₂) hK8 h₂, ?_, (pcov (pre_of p₁) h₁.pc hK8).1, (pcov (pre_of p₁) h₁.pc hK8).2,
      (pcov (pre_of p₂) h₂.pc hK8).1, (pcov (pre_of p₂) h₂.pc hK8).2, hsp⟩
    simp only [parK, State.withRegions_gpr, State.withRegions_mem, State.callEntry_rsp,
      ce_gpr' _ (by decide : Reg.rdi ≠ .rsp), ce_gpr' _ (by decide : Reg.rsi ≠ .rsp), h₁.rdi, h₂.rdi, h₁.rsi, h₂.rsi]
    rw [pbytes (pre_of p₁) hK8 hK h₁.pc, pbytes (pre_of p₂) hK8 hK h₂.pc, pub_B hq hK8]
    simp only [hq.2.1, hq.2.2.1, aP, at', scr, hsp, and_self]

theorem step_ct {w : Option Bool} {K : Nat} (hK : K < 8) :
    RelCT isa (RR fun σ s => PC σ (nF w) K s) (step w K) (RR fun σ s => PC σ (nF w) (K + 1) s) := by
  refine RelCT.seq (R := RR fun σ s => Done σ (nF w) K s) ?_ (relInv (fun _ _ _ h => and_ok h) (taintRel [] nil_regs (by taint_decide)))
  rcases w with _ | w
  · exact scalar_ct (by decide) hK
  · exact relInv (fun σ s hp h => vector_ok (pre_of hp) (F := 8) (by decide) hK h) (vector_ct (F := 8) (by decide) hK)

theorem steps_ct {w : Option Bool} : ∀ {n : Nat}, n ≤ 8 →
    RelCT isa (RR fun σ s => PC σ (nF w) 0 s) (steps w n) (RR fun σ s => PC σ (nF w) n s)
  | 0, _ => relInv (fun _ _ _ h => WP.block_nil h) nil_ct
  | n + 1, hn => RelCT.seq (steps_ct (by omega_using [hn])) (step_ct hn)

theorem ct {o : Impl.Sha3.X86_64.X4R.Order} {w : Option Bool} : ConstantTime isa r8K.pre r8K.pub (rej8 w o) := by
  refine relStart (Q := fun _ _ => True) (RelCT.seq (relInv (I' := fun σ s => PC σ 0 0 s) (fun σ s hp h => by rw [h]; exact pro_ok (pre_of hp))
    (taintRel [.rdi, .rsi, .rdx] (fun x y ⟨σ₁, σ₂, _, _, hq, h₁, h₂⟩ r hr => ?_) (by taint_decide)))
      (RelCT.seq fills_ct (RelCT.seq (steps_ct (by decide)) (taintRel [.r12, .r13, .rbx] (fun _ _ h => pc_regs h) (by taint_decide)))))
  subst h₁ h₂
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  exacts [hq.1, hq.2.1, hq.2.2.1]

/-! ## What callers need -/

/-- The result: whether each seed has 256 coefficients in its first 1008 bytes of output. -/
def rej8Res (m : Mem) (a : Addr) : BitVec 32 :=
  if (List.range 8).all (fun k => (rnFold [] (G (seed4 m a k) 1008)).length == 256) then 1 else 0

theorem seed4_of272 {m m' : Mem} {a a' : Addr} (h : bytesAt m a 272 = bytesAt m' a' 272) {k : Nat} (hk : k < 8) :
    seed4 m a k = seed4 m' a' k := by
  unfold seed4
  rw [← Proof.MlKem.bytesAt_slice m a (show 34 * k + 34 ≤ 272 by omega_using [hk]),
    ← Proof.MlKem.bytesAt_slice m' a' (show 34 * k + 34 ≤ 272 by omega_using [hk]), h]

/-- The result depends only on the 272 bytes of the seeds. -/
theorem rej8Res_congr {m m' : Mem} {a a' : Addr} (h : bytesAt m a 272 = bytesAt m' a' 272) :
    rej8Res m a = rej8Res m' a' := by
  have e : ((List.range 8).all fun k => (rnFold [] (G (seed4 m a k) 1008)).length == 256) =
      ((List.range 8).all fun k => (rnFold [] (G (seed4 m' a' k) 1008)).length == 256) := by
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact ⟨fun H k hk => by rw [← seed4_of272 h (List.mem_range.mp hk)]; exact H k hk,
      fun H k hk => by rw [seed4_of272 h (List.mem_range.mp hk)]; exact H k hk⟩
  simp only [rej8Res, e]

/-- Within the bound it samples to, so within `maxBounds`'s. -/
theorem rej8Res_max {m : Mem} {a : Addr} (h : rej8Res m a = 1) {k : Nat} (hk : k < 8) {B : Nat} (hB : 1008 ≤ B) :
    (Spec.MlDsa.rejNTTPoly B (seed4 m a k)).isSome := by
  unfold rej8Res at h
  by_cases hall : ((List.range 8).all fun k => (rnFold [] (G (seed4 m a k) 1008)).length == 256) = true
  · have hs : (rnFold [] (G (seed4 m a k) 1008)).length = 256 := by
      simpa using List.all_eq_true.mp hall k (List.mem_range.mpr hk)
    rw [Proof.MlDsa.KeyGen.rejNTTPoly_mono hB (rejNTT_some hs)]; rfl
  · rw [ite_eq_right hall] at h; exact absurd h (by decide)

theorem r8_post {s s' : State} (h : r8K.post s s') :
    let r := (s'.gpr .rax).setWidth 32
    (r = 1 → ∀ k < 8, Proof.MlDsa.Reduced s'.mem (poly4 (s.gpr .rsi) k)) ∧
      ((r = 1 ∧ ∀ k < 8, ∃ b : Spec.MlDsa.Bounds, Spec.MlDsa.rejNTTPoly b.rejNTT
          (seed4 s.mem (s.gpr .rdi) k) = some (Proof.MlDsa.polyAt s'.mem (poly4 (s.gpr .rsi) k))) ∨
        (r = 0 ∧ ∃ k < 8, Spec.MlDsa.rejNTTPoly Spec.MlDsa.minBounds.rejNTT (seed4 s.mem (s.gpr .rdi) k) = none)) := by
  obtain ⟨hr, hp⟩ := h
  intro r
  by_cases hall : ((List.range 8).all fun k =>
      (rnFold [] (G (seed4 s.mem (s.gpr .rdi) k) 1008)).length == 256) = true
  · rw [ite_eq_left hall] at hr
    have hs : ∀ k < 8, (rnFold [] (G (seed4 s.mem (s.gpr .rdi) k) 1008)).length = 256 := fun k hk => by
      simpa using List.all_eq_true.mp hall k (List.mem_range.mpr hk)
    refine ⟨fun _ k hk => (hp k hk (hs k hk)).1, .inl ⟨hr, fun k hk => ⟨{ Spec.MlDsa.minBounds with rejNTT := 1008 }, ?_⟩⟩⟩
    show Spec.MlDsa.rejNTTPoly 1008 _ = _
    rw [rejNTT_some (hs k hk), (hp k hk (hs k hk)).2]
  · rw [ite_eq_right hall] at hr
    refine ⟨fun h1 => absurd (hr.symm.trans h1) (by decide), .inr ⟨hr, ?_⟩⟩
    simp only [List.all_eq_true, List.mem_range, Classical.not_forall, beq_iff_eq] at hall
    obtain ⟨k, hk, hk'⟩ := hall
    exact ⟨k, hk, rejNTT_none (B := 1008) (by decide) (by decide) hk'⟩

theorem r8_pre (s : State) (h : (rejNTT8Contract X86_64.abi 24).pre s) : r8K.pre s := by
  revert s h
  sig_implies_pre [rejNTT8Contract, rejNTT8Sig, r8K, X86_64.abi, X86_64.argRegs]

/-- The public data of two calls include their seeds. -/
theorem r8_pub {S : Nat} (s₁ s₂ : State) (h : (rejNTT8Contract X86_64.abi S).pub s₁ s₂) :
    bytesAt s₁.mem (s₁.gpr .rdi) 272 = bytesAt s₂.mem (s₂.gpr .rdi) 272 := by
  sig_pub [rejNTT8Contract, rejNTT8Sig, X86_64.abi, X86_64.argRegs] at h
  obtain ⟨_, hb, _⟩ := h
  exact leakBytes_inj hb

/-- A state satisfying the precondition. -/
def r8Sat : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x2000 | .rdx => 0x4000 | .rsp => 0x10000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x1000, 272⟩]
  wr := [⟨0x2000, 8192⟩, ⟨0x4000, 9216⟩]

theorem rej8_verified {o : Impl.Sha3.X86_64.X4R.Order} {w : Option Bool} : Verified X86_64.target (rej8 w o) (rejNTT8Contract X86_64.abi 24) :=
  Verified.of_correct correct ct
    { pre := r8_pre
      post := by
        intro s s' _ h
        sig_post [rejNTT8Contract, rejNTT8Sig, r8K, X86_64.abi, X86_64.argRegs]
        exact r8_post h
      pub := by
        intro s₁ s₂ _ _ h
        sig_pub [rejNTT8Contract, rejNTT8Sig, r8K, X86_64.abi, X86_64.argRegs] at h
        sig_split h
        sig_reduce [rejNTT8Contract, rejNTT8Sig, r8K, X86_64.abi, X86_64.argRegs]
        sig_and_intros
        sig_close
        all_goals first | with_reducible assumption | exact leakBytes_inj ‹_›
      sat := by
        sig_implies_sat [rejNTT8Contract, rejNTT8Sig, r8K, X86_64.abi, X86_64.argRegs] [r8Sat] using r8Sat }

/-- The result, which signing branches on. -/
theorem rej8_ret {o : Impl.Sha3.X86_64.X4R.Order} {w : Option Bool} {s s' : State} {t : List Leak} (h : (rejNTT8Contract X86_64.abi 24).pre s)
    (e : Exec isa (rej8 w o) s t s') : (s'.gpr .rax).setWidth 32 = rej8Res s.mem (s.gpr .rdi) := by
  obtain ⟨_, _, e', _, hq⟩ := correct s (r8_pre s h)
  obtain ⟨-, rfl⟩ := Exec.det e e'
  exact hq.1

end VG.Proof.MlDsa.X86_64.Rej8
