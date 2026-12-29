module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.Rej8
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.Parse
public import VerifiedGarbage.Proof.Sha3.X86_64.X4.Shake34
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejNttShortCT
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.Rej8Contract
import VerifiedGarbage.Proof.MlDsa.Sample.Hash
import VerifiedGarbage.Proof.Sha3.X86_64.Stream.Pad
import VerifiedGarbage.Proof.Sha3.Stream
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
import VerifiedGarbage.Proof.Framework.Family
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
# ML-DSA on x86-64: `vg_mldsa_rej_ntt_poly8`, `vg_mldsa_rej_ntt_poly7_absorb` and `vg_mldsa_rej_ntt_poly3_absorb`

After `fills`, the scratch space holds 840 bytes of output of each seed. After
`step K`, polynomial `K` is the seed's `RejNTTPoly` if it has 256 coefficients,
and `r14` records whether the first `K + 1` do (`PC`).

The functions are `rejs w h N`. The proof is of `rejs w (m != 0) N` with `m` blocks
of data absorbed (`Pre`, `gK`): for `m = 0` and eight seeds that is `rej8`, and otherwise
`rejh`, which says nothing about the first polynomial (`lo' m = 1`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Rej8

open VG VG.X86_64
open VG.Impl.MlDsa.X86_64.Sample (rejNTTShort)
open VG.Impl.MlDsa.X86_64.Sample.Rej8
open VG.Impl.Sha3.X86_64.Shake34 (shake34 nS)
open VG.Impl.MlKem.X86_64 (at_)
open VG.Proof.MlKem.X86_64 (Keep relInv taintRel relStart Rel2 pR retR ret_disj24 clear_callee stk_disj24' ce_bytesAt24 ce_gpr' WP.keep nosp_of
  gprPreserved_of)
open VG.Proof.MlKem.X86_64.S4 (sx_ofNat)
open VG.Proof.MlKem (xofByte bytesAt_frame xof_squeezeFrom_getElem)
open VG.Proof.MlDsa.X86_64.Sample (rnK nil_regs leakBytes_inj)
open VG.Proof.MlDsa.X86_64.Sample.Parse (parK)
open VG.Proof.Sha3.X86_64.Shake34 (shK ahR ahW absK mem_ahR mem_ahW)
open VG.Proof.MlDsa.Sample (rnFold toPoly rnFold_append rnFold_full rnFold_length_le rejNTT_some rejNTT_none Stored stored_polyIs G_eq G_take G_length)
open VG.Proof.MlDsa.Arith (polyIs_frame)
open VG.Spec.MlDsa (G Zq)
open VG.Spec.Sha3 (bytesAt stateAt)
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
abbrev scrR : Region := ⟨scr σ, 9216⟩
abbrev stkR : Region := below (σ.gpr .rsp) 24
/-- `scratch + off`. -/
abbrev at' (off : Nat) : Addr := scr σ + BitVec.ofNat 64 off
/-- The coefficients of seed `k`. -/
abbrev L (k : Nat) : List Zq := rnFold [] (G (B σ k) 1008)
end

theorem _root_.VG.Impl.MlDsa.X86_64.Sample.Rej8.Count.num_le (N : Count) : N.num ≤ 8 := by cases N <;> decide

theorem _root_.VG.Impl.MlDsa.X86_64.Sample.Rej8.Count.le_num (N : Count) : 4 ≤ N.num := by cases N <;> decide

theorem _root_.VG.Impl.MlDsa.X86_64.Sample.Rej8.Count.lt {N : Count} {k : Nat} (h : k < N.num) : k < 8 :=
  Nat.lt_of_lt_of_le h N.num_le

/-- The first polynomial that is written. -/
abbrev lo' (m : Nat) : Nat := lo (m != 0)

theorem lo_le (m : Nat) : lo' m ≤ 1 := by unfold lo' lo; cases m != 0 <;> decide
theorem lo_zero : lo' 0 = 0 := rfl
theorem lo_pos {m : Nat} (h : m ≠ 0) : lo' m = 1 := by rw [lo', show (m != 0) = true by simpa using h]; rfl

/-- The polynomials that are written, of `N` seeds. -/
abbrev aR (σ : State) (m : Nat) (N : Count) : Region := ⟨aP σ + BitVec.ofNat 64 (1024 * lo' m), 1024 * (N.num - lo' m)⟩
/-- The sponge's state, and the data it absorbs. -/
abbrev stR (σ : State) : Region := ⟨σ.gpr .rcx, 200⟩
abbrev datR (σ : State) (m : Nat) : Region := ⟨σ.gpr .r8, 136 * m⟩

/-- Whether the seeds before `n`, from `lo' m` on, have 256 coefficients. -/
def okN (σ : State) (m n : Nat) : Nat := if (List.range n).all fun k => decide (k < lo' m) || (L σ k).length == 256 then 1 else 0

/-- What the sponge's arguments satisfy. -/
structure HS (σ : State) (m : Nat) (N : Count) : Prop where
  r9 : σ.gpr .r9 = BitVec.ofNat 64 (5 - m)
  st : ∀ r ∈ [sdR σ, aR σ m N, scrR σ, datR σ m, stkR σ, retR σ], r.Disjoint (stR σ)
  dat : ∀ r ∈ [aR σ m N, scrR σ, stkR σ], (datR σ m).Disjoint r

/-- The precondition, by name, with `m` blocks to absorb. -/
structure Pre (σ : State) (m : Nat) (N : Count) : Prop where
  rd : σ.rd = sdR σ :: ahR m σ
  wr : σ.wr = aR σ m N :: scrR σ :: ahW m σ
  sd_a : (sdR σ).Disjoint (aR σ m N)
  sd_scr : (sdR σ).Disjoint (scrR σ)
  a_scr : (aR σ m N).Disjoint (scrR σ)
  ret_a : (retR σ).Disjoint (aR σ m N)
  ret_scr : (retR σ).Disjoint (scrR σ)
  stk_sd : (stkR σ).Disjoint (sdR σ)
  stk_a : (stkR σ).Disjoint (aR σ m N)
  stk_scr : (stkR σ).Disjoint (scrR σ)
  scr_lt : (scr σ).toNat + 9216 ≤ 2 ^ 64
  m_le : m ≤ 5
  hs : m ≠ 0 → HS σ m N

theorem aR_zero (σ : State) : aR σ 0 .eight = ⟨aP σ, 8192⟩ := by
  rw [aR, lo_zero, Nat.mul_zero, show Count.eight.num = 8 from rfl, Nat.sub_zero, show aP σ + BitVec.ofNat 64 0 = aP σ from BitVec.add_zero _]

theorem pre_of {σ : State} (h : r8K.pre σ) : Pre σ 0 .eight := by
  obtain ⟨h1, h2, h3, h4, h5, _, h7, h8, h9, h10, h11, _, h13⟩ := h
  exact ⟨h1, by rw [aR_zero]; exact h2, by rw [aR_zero]; exact h3, h4, by rw [aR_zero]; exact h5, by rw [aR_zero]; exact h7, h8, h9,
    by rw [aR_zero]; exact h10, h11, h13, by decide, fun h => absurd rfl h⟩

/-! ## The sponge -/

/-- The sponge's state in the memory `M`: with the data absorbed if `H`. -/
def SP (σ : State) (m : Nat) (H : Bool) (M : Mem) : Prop := m ≠ 0 →
  if H then ∀ msg, Spec.Sha3.Repr σ.mem (σ.gpr .rcx) 136 msg → msg.length % 136 = 0 →
    Spec.Sha3.Repr M (σ.gpr .rcx) 136 (msg ++ bytesAt σ.mem (σ.gpr .r8) (136 * m))
  else stateAt M (σ.gpr .rcx) = stateAt σ.mem (σ.gpr .rcx)

theorem SP.old {σ : State} {m : Nat} {M : Mem} (h : SP σ m false M) (h0 : m ≠ 0) :
    stateAt M (σ.gpr .rcx) = stateAt σ.mem (σ.gpr .rcx) := by
  have h := h h0
  rwa [ite_eq_right (by decide)] at h

theorem SP.congr {σ : State} {m : Nat} {H : Bool} {M M' : Mem} (h : SP σ m H M)
    (e : m ≠ 0 → stateAt M' (σ.gpr .rcx) = stateAt M (σ.gpr .rcx)) : SP σ m H M' := by
  intro h0
  have h := h h0
  cases H
  · exact (e h0).trans h
  · intro msg h1 h2
    have := h msg h1 h2
    unfold Spec.Sha3.Repr at this ⊢
    rw [e h0, this]

/-- A state in memory, after writes outside it. -/
theorem stateAt_frame {rs : List Region} {M M' : Mem} {p : Addr} (hf : Frame rs M M') (hd : ∀ r ∈ rs, Region.Disjoint ⟨p, 200⟩ r) :
    stateAt M' p = stateAt M p :=
  Proof.Sha3.stateAt_congr fun _ hi => hf.bytes (R := ⟨p, 200⟩) hd (by show 200 ≤ 2 ^ 64; decide) hi

/-- The blocks `D` absorbed into the state that represents whole blocks. -/
theorem repr_abs {M M' : Mem} {p : Addr} {msg D : List Byte} {m : Nat} (h : Spec.Sha3.Repr M p 136 msg) (hl : msg.length % 136 = 0)
    (hD : D.length = 136 * m) (e : stateAt M' p = (List.range m).foldl (fun S i => Spec.Sha3.keccakF
      (Spec.Sha3.xorBytes S (Spec.Sha3.block 136 D i))) (stateAt M p)) : Spec.Sha3.Repr M' p 136 (msg ++ D) := by
  obtain ⟨q, hq⟩ : ∃ q, msg.length = 136 * q := ⟨msg.length / 136, by omega_using [hl]⟩
  unfold Spec.Sha3.Repr at h ⊢
  rw [hq, Nat.mul_div_cancel_left _ (by decide), List.drop_eq_nil_of_le (by omega_using [hq]), Proof.Sha3.xorBytes_nil,
    Proof.Sha3.absorb_eq, hq, Nat.mul_div_cancel_left _ (by decide)] at h
  have hL : (msg ++ D).length = 136 * (q + m) := by rw [List.length_append, hq, hD]; omega_using []
  rw [hL, Nat.mul_div_cancel_left _ (by decide), List.drop_eq_nil_of_le (by omega_using [hL]), Proof.Sha3.xorBytes_nil,
    Proof.Sha3.absorb_eq, hL, Nat.mul_div_cancel_left _ (by decide), e, h]
  have : ∀ i ≤ m, (List.range i).foldl (fun S i => Spec.Sha3.keccakF (Spec.Sha3.xorBytes S (Spec.Sha3.block 136 D i)))
      (Proof.Sha3.absorbN 136 msg q) = Proof.Sha3.absorbN 136 (msg ++ D) (q + i) := by
    intro i
    induction i with
    | zero => intro _; rw [List.range_zero, List.foldl_nil, Nat.add_zero, Proof.Sha3.absorbN_append _ (by omega_using [hq])]
    | succ i ih =>
      intro hi
      rw [List.range_succ, List.foldl_append, ih (by omega_using [hi]), List.foldl_cons, List.foldl_nil, ← Nat.add_assoc, Proof.Sha3.absorbN_succ]
      refine congrArg (fun B => Spec.Sha3.keccakF (Spec.Sha3.xorBytes _ B)) ?_
      rw [Spec.Sha3.block, Spec.Sha3.block, show 136 * (q + i) = msg.length + 136 * i by omega_using [hq], List.drop_length_add_append]
  exact this m (Nat.le_refl _)

/-- `rejs w (m != 0) N`, with `m` blocks of data: `Pre`, the result and the polynomials from `lo' m` on, and the
sponge's state after the data. -/
def gK (m : Nat) (N : Count) : Contract isa where
  pre s := Pre s m N
  post s s' := (s'.gpr .rax).setWidth 32 = BitVec.ofNat 32 (okN s m N.num) ∧
    (∀ k < N.num, lo' m ≤ k → (L s k).length = 256 → PolyIs s'.mem (poly4 (aP s) k) (toPoly (L s k))) ∧ SP s m (m != 0) s'.mem
  pub s₁ s₂ := r8K.pub s₁ s₂ ∧ (m ≠ 0 → s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .r8 = s₂.gpr .r8)

/-- What holds between the pieces, with the data absorbed if `H`, the output of `F` seeds in the scratch
space and `K` polynomials. -/
structure PC (σ : State) (m : Nat) (N : Count) (H : Bool) (F K : Nat) (s : State) : Prop where
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  rbx : s.gpr .rbx = scr σ
  r12 : s.gpr .r12 = sd σ
  r13 : s.gpr .r13 = aP σ
  rsp : s.gpr .rsp = σ.gpr .rsp
  rbp : s.gpr .rbp = σ.gpr .rbp
  r15 : s.gpr .r15 = σ.gpr .r15
  saved : ∀ i < 4, s.mem.readW (at' σ (oSave + 8 * i)) 64 = σ.gpr (saved.getD i .rbx)
  frame : Frame ([aR σ m N, scrR σ, stkR σ] ++ ahW m σ) σ.mem s.mem
  st : SP σ m H s.mem
  buf : ∀ k < F, lo' m ≤ k → ∀ p < 840, s.mem (at' σ (840 * k + p)) = xofByte (B σ k) p
  r14 : s.gpr .r14 = BitVec.ofNat 64 (okN σ m K)
  polys : ∀ k < K, lo' m ≤ k → (L σ k).length = 256 → PolyIs s.mem (poly4 (aP σ) k) (toPoly (L σ k))

section
variable {σ : State} {m : Nat} {N : Count} {H : Bool} (hp : Pre σ m N)
include hp

omit hp in
/-- `PC` after code that writes no memory and keeps its registers. -/
theorem PC.keep {F K : Nat} {s s' : State} (h : PC σ m N H F K s) (hm : s'.mem = s.mem) {rs : List Reg}
    (hk : Keep rs s s') (hrs : ∀ r ∈ [Reg.rbx, .r12, .r13, .rsp, .rbp, .r15, .r14], r ∉ rs) : PC σ m N H F K s' :=
  ⟨hk.2.1.trans h.rd, hk.2.2.trans h.wr, by rw [hk.gpr (hrs .rbx (by simp)), h.rbx], by rw [hk.gpr (hrs .r12 (by simp)), h.r12],
    by rw [hk.gpr (hrs .r13 (by simp)), h.r13], by rw [hk.gpr (hrs .rsp (by simp)), h.rsp], by rw [hk.gpr (hrs .rbp (by simp)), h.rbp],
    by rw [hk.gpr (hrs .r15 (by simp)), h.r15], by rw [hm]; exact h.saved, by rw [hm]; exact h.frame, by rw [hm]; exact h.st, by rw [hm]; exact h.buf,
    by rw [hk.gpr (hrs .r14 (by simp)), h.r14], by rw [hm]; exact h.polys⟩

omit hp in
theorem sub_scr {a n : Nat} (h : a + n ≤ 9216) : Region.Sub ⟨at' σ a, n⟩ (scrR σ) := Offset.sub_base _ h

omit hp in
theorem sub_poly {K : Nat} (hK : K < N.num) (hl : lo' m ≤ K) : Region.Sub (pR (poly4 (aP σ) K)) (aR σ m N) :=
  Offset.sub _ (by omega_using [hl]) (by omega_using [hK, hl, N.num_le])

omit hp in
theorem poly_off {K : Nat} (hl : lo' m ≤ K) :
    poly4 (aP σ) K = aP σ + BitVec.ofNat 64 (1024 * lo' m) + BitVec.ofNat 64 (1024 * (K - lo' m)) := by
  rw [Offset.add_add, show 1024 * lo' m + 1024 * (K - lo' m) = 1024 * K by omega_using [hl], poly4]

/-- A region apart from what `PC` lets change is apart from each of its parts. -/
theorem fr_st {r : Region} (hr : r ∈ [aR σ m N, scrR σ, stkR σ]) (h0 : m ≠ 0) : (stR σ).Disjoint r :=
  ((hp.hs h0).st r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl | rfl <;> simp)).symm

omit hp in
/-- What is apart from the regions written is as at entry. -/
theorem fr_mem {R : Region} (h : ∀ r ∈ [aR σ m N, scrR σ, stkR σ], R.Disjoint r) (h' : m ≠ 0 → R.Disjoint (stR σ)) :
    ∀ r ∈ [aR σ m N, scrR σ, stkR σ] ++ ahW m σ, R.Disjoint r := fun r hr => by
  rcases List.mem_append.mp hr with hr | hr
  · exact h r hr
  · by_cases h0 : m = 0
    · rw [ahW, ite_eq_left h0] at hr; exact absurd hr List.not_mem_nil
    · rw [mem_ahW h0] at hr; rw [List.mem_singleton.mp hr]; exact h' h0

omit hp in
theorem sub_sd {a n : Nat} (h : a + n ≤ 272) : Region.Sub ⟨sd σ + BitVec.ofNat 64 a, n⟩ (sdR σ) := Offset.sub_base _ h

/-- `PC` after a call that writes `K'` polynomial, the working space and the stack. -/
theorem PC.call {F K : Nat} (hF : F ≤ 8) (hK : K < N.num) (hl : lo' m ≤ K) {s s' : State} (h : PC σ m N H F K s) (hrd : s'.rd = s.rd)
    (hwr : s'.wr = s.wr) (hg : ∀ r ∈ calleeSaved, s'.gpr r = s.gpr r)
    (hf : Frame [pR (poly4 (aP σ) K), ⟨at' σ oWork, 2368⟩, stkR σ] s.mem s'.mem) : PC σ m N H F K s' := by
  have hd : ∀ a n, a + n ≤ 6720 ∨ 9088 ≤ a ∧ a + n ≤ 9216 →
      ∀ r ∈ [pR (poly4 (aP σ) K), ⟨at' σ oWork, 2368⟩, stkR σ], Region.Disjoint ⟨at' σ a, n⟩ r := by
    intro a n han r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (hp.a_scr.symm.sub_left (sub_scr (by omega_using [han]))).sub_right (sub_poly hK hl)
    · exact Offset.disjoint _ (by simp only [oWork]; omega_using [han]) (by omega_using [han]) (by simp only [oWork]; omega_using [])
    · exact (hp.stk_scr.sub_right (sub_scr (by omega_using [han]))).symm
  refine ⟨hrd.trans h.rd, hwr.trans h.wr, by rw [hg .rbx (by decide), h.rbx], by rw [hg .r12 (by decide), h.r12],
    by rw [hg .r13 (by decide), h.r13], by rw [hg .rsp (by decide), h.rsp], by rw [hg .rbp (by decide), h.rbp],
    by rw [hg .r15 (by decide), h.r15], fun i hi => ?_, h.frame.trans (hf.sub ?_), h.st.congr fun h0 => stateAt_frame hf fun r hr => ?_,
    fun k hk hlk p hp' => ?_,
    by rw [hg .r14 (by decide), h.r14], fun k hk hlk e => ?_⟩
  · rw [hf.readW (Region.contains_self _ _) (hd _ _ (by simp only [oSave]; omega_using [hi])) (by decide)]
    exact h.saved i hi
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨aR σ m N, by simp, sub_poly hK hl⟩
    · exact ⟨scrR σ, by simp, sub_scr (by simp only [oWork]; omega_using [])⟩
    · exact ⟨stkR σ, by simp, fun _ h => h⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (fr_st hp (by simp) h0).sub_right (sub_poly hK hl)
    · exact (fr_st hp (r := scrR σ) (by simp) h0).sub_right (sub_scr (by simp only [oWork]; omega_using []))
    · exact fr_st hp (by simp) h0
  · rw [← h.buf k hk hlk p hp']
    have := hf.bytes (R := ⟨at' σ (840 * k), 840⟩) (hd _ _ (by omega_using [hk, hF])) (by simp) hp'
    simpa only [at', Offset.add_add] using this
  · refine polyIs_frame hf (fun r hr => ?_) (h.polys k hk hlk e)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact Offset.disjoint (aP σ) (d := 1024 * k) (n := 1024) (e := 1024 * K) (k := 1024) (by omega_using [hk]) (by omega_using [hK, hk, N.num_le])
        (by omega_using [hK, N.num_le])
    · exact (hp.a_scr.sub_left (sub_poly (by omega_using [hK, hk, N.num_le]) hlk)).sub_right (sub_scr (by simp only [oWork]; omega_using []))
    · exact (hp.stk_a.sub_right (sub_poly (by omega_using [hK, hk, N.num_le]) hlk)).symm

/-! ## The output -/

omit hp in
/-- The first 840 bytes of the output decide, if they suffice. -/
theorem full_eq {k : Nat} (h : (rnFold [] (G (B σ k) 840)).length = 256) : rnFold [] (G (B σ k) 840) = L σ k := by
  have he : G (B σ k) 1008 = G (B σ k) 840 ++ (G (B σ k) 1008).drop 840 := by
    rw [← G_take (B σ k) (d := 840) (d' := 1008) (by decide), List.take_append_drop]
  rw [L, he, rnFold_append _ _ _ (by rw [G_length]), rnFold_full h]

omit hp in
theorem buf_eq {F K k : Nat} {s : State} (h : PC σ m N H F K s) (hk : k < F) (hl : lo' m ≤ k) : bytesAt s.mem (at' σ (840 * k)) 840 = G (B σ k) 840 := by
  apply List.ext_getElem (by rw [G_length, bytesAt, List.length_map, List.length_range])
  intro i h₁ _
  have hi : i < 840 := by simpa [bytesAt] using h₁
  have e := xof_squeezeFrom_getElem (B σ k) (pos := 0) (d := 840) hi
  rw [Nat.zero_add] at e
  simp only [G_eq, e, bytesAt, List.getElem_map, List.getElem_range, at', Offset.add_add]
  exact h.buf k hk hl i hi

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
theorem sh_nosp (w fast : Bool) : NoSp (shake34 w fast) := nosp_of (by family_decide (cases w <;> cases fast) => decide +kernel)
omit hp in
theorem sh_depth (w fast : Bool) : (shake34 w fast).depth ≤ 1 := by family_decide (cases w <;> cases fast) => decide +kernel

theorem seed_bytes {K : Nat} (hK : K < 8) {M : Mem} (hf : Frame ([aR σ m N, scrR σ, stkR σ] ++ ahW m σ) σ.mem M) :
    bytesAt M (sd σ + BitVec.ofNat 64 (34 * K)) 34 = B σ K := by
  rw [bytesAt_frame hf (fr_mem (by simpa using ⟨hp.sd_a.sub_left (sub_sd (by omega_using [hK])),
    hp.sd_scr.sub_left (sub_sd (by omega_using [hK])), (hp.stk_sd.sub_right (sub_sd (by omega_using [hK]))).symm⟩)
      fun h0 => ((hp.hs h0).st (sdR σ) (by simp)).sub_left (sub_sd (by omega_using [hK]))) (by decide)]
  rfl

theorem work_lt : (at' σ oWork).toNat + 2048 ≤ 2 ^ 64 := by
  have := hp.scr_lt
  rw [at', Offset.toNat_add_ofNat, Nat.mod_eq_of_lt (show oWork < 2 ^ 64 by decide),
    Nat.mod_eq_of_lt (by simp only [oWork]; omega_using [this])]
  simp only [oWork]; omega_using [this]

omit hp in
theorem below_le {n : Nat} (hn : n ≤ 24) : Region.Sub (below (σ.gpr .rsp) n) (stkR σ) := below_sub hn (by decide)

/-- The arguments of the call of `vg_mldsa_rej_ntt_poly` on seed `K`. -/
structure ArgS (σ : State) (m : Nat) (N : Count) (H : Bool) (F K : Nat) (s : State) : Prop where
  pc : PC σ m N H F K s
  rdi : s.gpr .rdi = sd σ + BitVec.ofNat 64 (34 * K)
  rsi : s.gpr .rsi = poly4 (aP σ) K
  rdx : s.gpr .rdx = at' σ oWork

/-- After the polynomial. -/
structure Done (σ : State) (m : Nat) (N : Count) (H : Bool) (F K : Nat) (s : State) : Prop where
  pc : PC σ m N H F K s
  rax : (s.gpr .rax).setWidth 32 = if (L σ K).length = 256 then 1 else 0
  poly : (L σ K).length = 256 → PolyIs s.mem (poly4 (aP σ) K) (toPoly (L σ K))

omit hp in
theorem sargs_ok {F K : Nat} (hK : K < N.num) {s : State} (h : PC σ m N H F K s) :
    WP isa (.block [.mov .rdi (.reg .r12), .alu .add .rdi (.imm (BitVec.ofNat 32 (34 * K))),
      .mov .rsi (.reg .r13), .alu .add .rsi (.imm (BitVec.ofNat 32 (1024 * K))), .mov .rdx (.reg .rbx),
      .alu .add .rdx (.imm (BitVec.ofNat 32 oWork))]) s (ArgS σ m N H F K) :=
  WP.mono (WP.keep [.rdi, .rsi, .rdx] (Q := fun s' => s'.mem = s.mem ∧
      s'.gpr .rdi = sd σ + BitVec.ofNat 64 (34 * K) ∧ s'.gpr .rsi = poly4 (aP σ) K ∧ s'.gpr .rdx = at' σ oWork)
    (by xrun [h.r12, h.r13, h.rbx, sx_ofNat (x := 34 * K) (by omega_using [hK, N.num_le]), sx_ofNat (x := 1024 * K) (by omega_using [hK, N.num_le]),
          sx_ofNat (x := oWork) (by decide)]; rfl) rfl)
    fun _ ⟨⟨hm, hdi, hsi, hdx⟩, k⟩ => ⟨h.keep hm k (by decide), hdi, hsi, hdx⟩

/-- The regions of the call. -/
abbrev sRd (σ : State) (K : Nat) : List Region := [⟨sd σ + BitVec.ofNat 64 (34 * K), 34⟩]
abbrev sWr (σ : State) (K : Nat) : List Region := [pR (poly4 (aP σ) K), ⟨at' σ oWork, 2048⟩]

theorem scov {F K : Nat} {s : State} (h : PC σ m N H F K s) (hK : K < N.num) (hl : lo' m ≤ K) :
    Covers (sRd σ K ++ sWr σ K) (s.rd ++ s.wr) ∧ Covers (sWr σ K) s.wr := by
  rw [h.rd, h.wr, hp.rd, hp.wr]
  refine ⟨Covers.of_sub fun r hr => ?_, Covers.of_sub fun r hr => ?_⟩ <;>
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  · rcases hr with rfl | rfl | rfl
    · exact ⟨sdR σ, by simp, 34 * K, rfl, by simp only; omega_using [hK, N.num_le]⟩
    · exact ⟨aR σ m N, by simp, 1024 * (K - lo' m), poly_off hl, by simp only; omega_using [hK, hl, N.num_le]⟩
    · exact ⟨scrR σ, by simp, oWork, rfl, by simp only [oWork]; omega_using []⟩
  · rcases hr with rfl | rfl
    · exact ⟨aR σ m N, by simp, 1024 * (K - lo' m), poly_off hl, by simp only; omega_using [hK, hl, N.num_le]⟩
    · exact ⟨scrR σ, by simp, oWork, rfl, by simp only [oWork]; omega_using []⟩

theorem sdk {K : Nat} (hK : K < 8) {s : State} (h : s.gpr .rsp = σ.gpr .rsp) :
    (below (s.gpr .rsp) 24).Disjoint ⟨sd σ + BitVec.ofNat 64 (34 * K), 34⟩ := by
  rw [h]; exact hp.stk_sd.sub_right (sub_sd (by omega_using [hK]))

theorem s_pre {F K : Nat} (hK : K < N.num) (hl : lo' m ≤ K) {s : State} (h : ArgS σ m N H F K s) :
    rnK.pre (s.callEntry.withRegions (sRd σ K) (sWr σ K)) := by
  have hsp : s.gpr .rsp = σ.gpr .rsp := h.pc.rsp
  have kS := sdk hp (Count.lt hK) hsp
  have kA : (below (s.gpr .rsp) 24).Disjoint (pR (poly4 (aP σ) K)) := by
    rw [hsp]; exact hp.stk_a.sub_right (sub_poly (σ := σ) hK hl)
  have kZ : (below (s.gpr .rsp) 24).Disjoint ⟨at' σ oWork, 2048⟩ := by
    rw [hsp]; exact hp.stk_scr.sub_right (sub_scr (by simp only [oWork]; omega_using []))
  simp only [rnK, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr,
    ce_gpr' s (by decide : Reg.rdi ≠ .rsp), ce_gpr' s (by decide : Reg.rsi ≠ .rsp),
    ce_gpr' s (by decide : Reg.rdx ≠ .rsp), h.rdi, h.rsi, h.rdx]
  exact ⟨trivial, trivial,
    (hp.sd_a.sub_left (sub_sd (by omega_using [hK, N.num_le]))).sub_right (sub_poly hK hl),
    (hp.sd_scr.sub_left (sub_sd (by omega_using [hK, N.num_le]))).sub_right (sub_scr (by simp only [oWork]; omega_using [])),
    (hp.a_scr.sub_left (sub_poly hK hl)).sub_right (sub_scr (by simp only [oWork]; omega_using [])),
    ret_disj24 s kS, ret_disj24 s kA, ret_disj24 s kZ, stk_disj24' s kS, stk_disj24' s kA, stk_disj24' s kZ, work_lt hp⟩

theorem scall_ok {F K : Nat} (hF : F ≤ 8) (hK : K < N.num) (hl : lo' m ≤ K) {s : State} (h : ArgS σ m N H F K s) :
    WP isa (.call "vg_mldsa_rej_ntt_poly" rejNTTShort) s (Done σ m N H F K) := by
  have hcv := scov hp h.pc hK hl
  refine WP.call VG.Proof.MlDsa.X86_64.Sample.RejNttShort.correct rn_nosp (by rw [rn_depth]; decide) (s_pre hp hK hl h) hcv.1 hcv.2
    fun s₃ hrd hwr hcs hf _ ⟨s₃', hm₃, hg₃, hpost⟩ => ?_
  rw [rn_depth, h.pc.rsp] at hf
  have h₃ : PC σ m N H F K s₃ := h.pc.call hp hF hK hl hrd hwr hcs (hf.sub fun r hr => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl) | rfl
    · exact ⟨_, List.mem_cons_self, fun _ h => h⟩
    · exact ⟨⟨at' σ oWork, 2368⟩, by simp, by simpa using Offset.sub_base (at' σ oWork) (d := 0) (n := 2048) (k := 2368) (by decide)⟩
    · exact ⟨stkR σ, by simp, fun _ h => h⟩)
  simp only [rnK, State.withRegions_gpr, State.withRegions_mem, ce_gpr' s (by decide : Reg.rdi ≠ .rsp),
    ce_gpr' s (by decide : Reg.rsi ≠ .rsp), h.rdi, h.rsi, hm₃, ce_bytesAt24 s (n := 34) (by decide) (sdk hp (Count.lt hK) h.pc.rsp),
    seed_bytes hp (Count.lt hK) h.pc.frame] at hpost
  rw [hg₃ .rax (by decide)] at hpost
  exact ⟨h₃, hpost.1, hpost.2⟩

theorem scalar_ok {F K : Nat} (hF : F ≤ 8) (hK : K < N.num) (hl : lo' m ≤ K) {s : State} (h : PC σ m N H F K s) : WP isa (scalar K) s (Done σ m N H F K) :=
  WP.seq (WP.mono (sargs_ok hK h) fun _ h' => scall_ok hp hF hK hl h')

/-! ## A group of candidates at a time -/

/-- The arguments of `parse` for seed `K`. -/
structure ArgP (σ : State) (m : Nat) (N : Count) (H : Bool) (F K : Nat) (s : State) : Prop where
  pc : PC σ m N H F K s
  rdi : s.gpr .rdi = at' σ (840 * K)
  rsi : s.gpr .rsi = poly4 (aP σ) K

/-- After `parse`. -/
structure Parsed (σ : State) (m : Nat) (N : Count) (H : Bool) (F K : Nat) (s : State) : Prop where
  pc : PC σ m N H F K s
  rax : (s.gpr .rax).setWidth 32 = if (rnFold [] (G (B σ K) 840)).length = 256 then 1 else 0
  poly : Stored s.mem (poly4 (aP σ) K) (rnFold [] (G (B σ K) 840))

omit hp in
theorem pargs_ok {F K : Nat} (hK : K < N.num) {s : State} (h : PC σ m N H F K s) :
    WP isa (.block [.mov .rdi (.reg .rbx), .alu .add .rdi (.imm (BitVec.ofNat 32 (840 * K))),
      .mov .rsi (.reg .r13), .alu .add .rsi (.imm (BitVec.ofNat 32 (1024 * K)))]) s (ArgP σ m N H F K) :=
  WP.mono (WP.keep [.rdi, .rsi] (Q := fun s' => s'.mem = s.mem ∧
      s'.gpr .rdi = at' σ (840 * K) ∧ s'.gpr .rsi = poly4 (aP σ) K)
    (by xrun [h.r13, h.rbx, sx_ofNat (x := 840 * K) (by omega_using [hK, N.num_le]), sx_ofNat (x := 1024 * K) (by omega_using [hK, N.num_le])]
        rfl) rfl)
    fun _ ⟨⟨hm, hdi, hsi⟩, k⟩ => ⟨h.keep hm k (by decide), hdi, hsi⟩

abbrev pRd (σ : State) (K : Nat) : List Region := [⟨at' σ (840 * K), 840⟩]
abbrev pWr (σ : State) (K : Nat) : List Region := [pR (poly4 (aP σ) K)]

theorem pcov {F K : Nat} {s : State} (h : PC σ m N H F K s) (hK : K < N.num) (hl : lo' m ≤ K) :
    Covers (pRd σ K ++ pWr σ K) (s.rd ++ s.wr) ∧ Covers (pWr σ K) s.wr := by
  rw [h.rd, h.wr, hp.rd, hp.wr]
  refine ⟨Covers.of_sub fun r hr => ?_, Covers.of_sub fun r hr => ?_⟩ <;>
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  · rcases hr with rfl | rfl
    · exact ⟨scrR σ, by simp, 840 * K, rfl, by simp only; omega_using [hK, N.num_le]⟩
    · exact ⟨aR σ m N, by simp, 1024 * (K - lo' m), poly_off hl, by simp only; omega_using [hK, hl, N.num_le]⟩
  · subst hr
    exact ⟨aR σ m N, by simp, 1024 * (K - lo' m), poly_off hl, by simp only; omega_using [hK, hl, N.num_le]⟩

theorem p_pre {F K : Nat} (hK : K < N.num) (hl : lo' m ≤ K) {s : State} (h : ArgP σ m N H F K s) :
    parK.pre (s.callEntry.withRegions (pRd σ K) (pWr σ K)) := by
  have kA : (below (s.gpr .rsp) 24).Disjoint (pR (poly4 (aP σ) K)) := by
    rw [h.pc.rsp]; exact hp.stk_a.sub_right (sub_poly (σ := σ) hK hl)
  simp only [parK, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr,
    ce_gpr' s (by decide : Reg.rdi ≠ .rsp), ce_gpr' s (by decide : Reg.rsi ≠ .rsp), h.rdi, h.rsi]
  exact ⟨trivial, trivial, (hp.a_scr.symm.sub_left (sub_scr (by omega_using [hK, N.num_le]))).sub_right (sub_poly hK hl), ret_disj24 s kA⟩

theorem pbytes {F K : Nat} (hK : K < N.num) (hl : lo' m ≤ K) (hF : K < F) {s : State} (h : PC σ m N H F K s) :
    bytesAt s.callEntry.mem (at' σ (840 * K)) 840 = G (B σ K) 840 := by
  rw [ce_bytesAt24 s (by decide) (by rw [h.rsp]; exact hp.stk_scr.sub_right (sub_scr (by omega_using [hK, N.num_le]))), buf_eq h hF hl]

theorem pcall_ok {z : Bool} {F K : Nat} (hF : F ≤ 8) (hK : K < F) (hK8 : K < N.num) (hl : lo' m ≤ K) {s : State} (h : ArgP σ m N H F K s) :
    WP isa (.call (bif z then "vg_mldsa_rej_ntt_parse_avx512" else "vg_mldsa_rej_ntt_parse") (parse z)) s (Parsed σ m N H F K) := by
  have hcv := pcov hp h.pc hK8 hl
  refine WP.call (VG.Proof.MlDsa.X86_64.Sample.Parse.correct z) (pa_nosp z) (by rw [pa_depth]; decide) (p_pre hp hK8 hl h) hcv.1 hcv.2
    fun s₃ hrd hwr hcs hf _ ⟨s₃', hm₃, hg₃, hpost⟩ => ?_
  rw [pa_depth, h.pc.rsp] at hf
  have h₃ : PC σ m N H F K s₃ := h.pc.call hp hF hK8 hl hrd hwr hcs (hf.sub fun r hr => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_cons_self, fun _ h => h⟩
    · exact ⟨stkR σ, by simp, below_le (by decide)⟩)
  simp only [parK, State.withRegions_gpr, State.withRegions_mem, ce_gpr' s (by decide : Reg.rdi ≠ .rsp),
    ce_gpr' s (by decide : Reg.rsi ≠ .rsp), h.rdi, h.rsi, hm₃, pbytes hp hK8 hl hK h.pc] at hpost
  rw [hg₃ .rax (by decide)] at hpost
  exact ⟨h₃, hpost.1, hpost.2⟩

/-- After the comparison of the result with 0. -/
structure Cmp (σ : State) (m : Nat) (N : Count) (H : Bool) (F K : Nat) (s : State) : Prop where
  par : Parsed σ m N H F K s
  zf : s.zf = some (decide ((rnFold [] (G (B σ K) 840)).length ≠ 256))

omit hp in
theorem cmp_ok {F K : Nat} {s : State} (h : Parsed σ m N H F K s) : WP isa (.block [.alu32 .cmp .rax (.imm 0)]) s (Cmp σ m N H F K) := by
  refine WP.mono (Q := fun s' : State => s'.mem = s.mem ∧ s'.zf = some ((s.gpr .rax).setWidth 32 - 0 == 0) ∧ s'.gpr = s.gpr ∧
    s'.rd = s.rd ∧ s'.wr = s.wr) (by xrun) fun s' ⟨hm, hz, hg, hr, hw⟩ =>
      ⟨⟨h.pc.keep hm (rs := []) ⟨fun r _ => by rw [hg], hr, hw⟩ (by decide), by rw [hg]; exact h.rax, by rw [hm]; exact h.poly⟩, ?_⟩
  rw [hz, h.rax]
  split <;> rename_i e <;> simp [e]

theorem vector_ok {z : Bool} {F K : Nat} (hF : F ≤ 8) (hK : K < F) (hK8 : K < N.num) (hl : lo' m ≤ K) {s : State} (h : PC σ m N H F K s) : WP isa (vector z K) s (Done σ m N H F K) := by
  refine WP.seq (WP.mono (pargs_ok hK8 h) fun _ h₁ => WP.seq (WP.mono (pcall_ok hp hF hK hK8 hl h₁) fun _ h₂ =>
    WP.seq (WP.mono (cmp_ok h₂) fun s₃ h₃ => ?_)))
  refine WP.ite _ h₃.zf (fun _ => scalar_ok hp hF hK8 hl h₃.par.pc) fun e => WP.block_nil ?_
  have e' : (rnFold [] (G (B σ K) 840)).length = 256 := by simpa using e
  have hf := full_eq e'
  exact ⟨h₃.par.pc, by rw [h₃.par.rax, hf], fun _ => by rw [← hf]; exact stored_polyIs h₃.par.poly e'⟩

/-! ## Every seed -/

omit hp in
theorem okN_low {K : Nat} (hl : K < lo' m) : okN σ m (K + 1) = okN σ m K := by
  simp only [okN, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true hl, Bool.true_or]

omit hp in
theorem okN_succ {K : Nat} (hl : lo' m ≤ K) : BitVec.setWidth 64 ((BitVec.ofNat 64 (okN σ m K)).setWidth 32 &&&
    (if (L σ K).length = 256 then 1 else 0)) = BitVec.ofNat 64 (okN σ m (K + 1)) := by
  simp only [okN, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
    decide_eq_false (Nat.not_lt.mpr hl), Bool.false_or]
  by_cases e : (L σ K).length = 256
  · rw [ite_eq_left e, show ((L σ K).length == 256) = true by simpa using e]
    cases (List.range K).all fun k => decide (k < lo' m) || (L σ k).length == 256 <;> rfl
  · rw [ite_eq_right e, show ((L σ K).length == 256) = false by simpa using e]
    cases (List.range K).all fun k => decide (k < lo' m) || (L σ k).length == 256 <;> rfl

omit hp in
theorem and_ok {F K : Nat} (hl : lo' m ≤ K) {s : State} (h : Done σ m N H F K s) : WP isa (.block [.alu32 .and .r14 (.reg .rax)]) s (PC σ m N H F (K + 1)) := by
  refine WP.mono (WP.keep [.r14] (Q := fun s' : State => s'.gpr .r14 =
    BitVec.setWidth 64 ((s.gpr .r14).setWidth 32 &&& (s.gpr .rax).setWidth 32) ∧ s'.mem = s.mem) (by xrun) (by decide))
      fun s₄ ⟨⟨h14, hm⟩, k⟩ => ?_
  have a := h.pc
  refine ⟨k.2.1.trans a.rd, k.2.2.trans a.wr, by rw [k.gpr (by decide), a.rbx], by rw [k.gpr (by decide), a.r12],
    by rw [k.gpr (by decide), a.r13], by rw [k.gpr (by decide), a.rsp], by rw [k.gpr (by decide), a.rbp],
    by rw [k.gpr (by decide), a.r15], by rw [hm]; exact a.saved, by rw [hm]; exact a.frame, by rw [hm]; exact a.st,
    by rw [hm]; exact a.buf, by rw [h14, a.r14, h.rax, okN_succ hl], fun k hk hlk e => ?_⟩
  rw [hm]
  by_cases ek : k = K
  · subst ek; exact h.poly e
  · exact a.polys k (by omega_using [hk, ek]) hlk e

/-- How many seeds' output `fills` writes. -/
abbrev nF (N : Count) : Option Bool → Nat
  | none => 0
  | some _ => N.num

omit hp in
theorem nF_le (w : Option Bool) : nF N w ≤ 8 := by rcases w with _ | _ | _ <;> cases N <;> decide

omit hp in
theorem num_nF (w : Bool) : N.num ≤ nF N (some w) := Nat.le_refl _

theorem step_ok {w : Option Bool} {K : Nat} (hK : K < N.num) (hl : lo' m ≤ K) {s : State} (h : PC σ m N H (nF N w) K s) :
    WP isa (step w K) s (PC σ m N H (nF N w) (K + 1)) := by
  refine WP.seq (WP.mono (Q := Done σ m N H (nF N w) K) ?_ fun _ h' => and_ok hl h')
  rcases w with _ | w
  · exact scalar_ok hp (nF_le none) hK hl h
  · exact vector_ok hp (nF_le _) (Nat.lt_of_lt_of_le hK (num_nF w)) hK hl h

theorem steps_ok {w : Option Bool} : ∀ {n : Nat}, n ≤ N.num → ∀ {s : State}, PC σ m N H (nF N w) 0 s →
    WP isa (steps w (m != 0) n) s (PC σ m N H (nF N w) n)
  | 0, _, _, h => WP.block_nil h
  | n + 1, hn, _, h => by
    rw [steps]
    split
    · rename_i hl
      exact WP.mono (steps_ok (by omega_using [hn]) h) fun _ a => ⟨a.rd, a.wr, a.rbx, a.r12, a.r13, a.rsp, a.rbp, a.r15, a.saved, a.frame, a.st,
        a.buf, by rw [okN_low hl]; exact a.r14, fun k hk hlk e => a.polys k (by have := hl; unfold lo' at hlk; omega_using [hk, hlk, this]) hlk e⟩
    · rename_i hl
      exact WP.seq (WP.mono (steps_ok (by omega_using [hn]) h) fun _ h' => step_ok hp hn (Nat.le_of_not_lt hl) h')

/-! ## Filling the output -/

/-- How many blocks a call of `shake34` absorbs: `m` if `hb`. -/
abbrev mf (hb : Bool) (m : Nat) : Nat := bif hb then m else 0

/-- The arguments of `shake34 w` for the seeds from `4 g` on. -/
structure ArgF (σ : State) (m : Nat) (N : Count) (H hb : Bool) (g : Nat) (s : State) : Prop where
  pc : PC σ m N H (4 * g) 0 s
  rdi : s.gpr .rdi = sd σ + BitVec.ofNat 64 (136 * g)
  rsi : s.gpr .rsi = at' σ (3360 * g)
  rdx : s.gpr .rdx = at' σ oWork
  rcx : s.gpr .rcx = bif hb then σ.gpr .rcx else scr σ
  r8 : s.gpr .r8 = bif hb then σ.gpr .r8 else scr σ
  r9 : s.gpr .r9 = BitVec.ofNat 64 (5 - mf hb m)

/-- The sponge's arguments are still in their registers. -/
abbrev Sp3 (σ s : State) : Prop := ∀ r ∈ [Reg.rcx, .r8, .r9], s.gpr r = σ.gpr r

theorem fargs_ok {hb : Bool} {g : Nat} (hg : g < 2) {s : State} (h : PC σ m N H (4 * g) 0 s) (hh : hb = true → m ≠ 0 ∧ Sp3 σ s) :
    WP isa (.block (([.mov .rdi (.reg .r12), .alu .add .rdi (.imm (BitVec.ofNat 32 (136 * g))), .mov .rsi (.reg .rbx),
      .alu .add .rsi (.imm (BitVec.ofNat 32 (3360 * g))), .mov .rdx (.reg .rbx), .alu .add .rdx (.imm (BitVec.ofNat 32 oWork))] : List Instr) ++
      bif hb then [] else [.mov .rcx (.reg .rbx), .mov .r8 (.reg .rbx), .mov32 .r9 (.imm 5)]))
      s (ArgF σ m N H hb g) := by
  cases hb
  · refine WP.mono (WP.keep [.rdi, .rsi, .rdx, .rcx, .r8, .r9] (Q := fun s' => s'.mem = s.mem ∧
        s'.gpr .rdi = sd σ + BitVec.ofNat 64 (136 * g) ∧ s'.gpr .rsi = at' σ (3360 * g) ∧ s'.gpr .rdx = at' σ oWork ∧
        s'.gpr .rcx = scr σ ∧ s'.gpr .r8 = scr σ ∧ s'.gpr .r9 = 5) ?_ (by rfl))
      fun _ ⟨⟨hm, hdi, hsi, hdx, hcx, h8, h9⟩, k⟩ => ⟨h.keep hm k (by decide), hdi, hsi, hdx, hcx, h8, h9⟩
    simp only [Bool.cond_false, List.cons_append, List.nil_append]
    xrun [h.r12, h.rbx, sx_ofNat (x := 136 * g) (by omega_using [hg]), sx_ofNat (x := 3360 * g) (by omega_using [hg]), sx_ofNat (x := oWork) (by decide)]
  · refine WP.mono (WP.keep [.rdi, .rsi, .rdx] (Q := fun s' => s'.mem = s.mem ∧
        s'.gpr .rdi = sd σ + BitVec.ofNat 64 (136 * g) ∧ s'.gpr .rsi = at' σ (3360 * g) ∧ s'.gpr .rdx = at' σ oWork) ?_ (by rfl))
      fun _ ⟨⟨hm, hdi, hsi, hdx⟩, k⟩ => ⟨h.keep hm k (by decide), hdi, hsi, hdx, (k.gpr (by decide)).trans ((hh rfl).2 _ (by decide)),
        (k.gpr (by decide)).trans ((hh rfl).2 _ (by decide)),
        ((k.gpr (by decide)).trans ((hh rfl).2 _ (by decide))).trans (hp.hs (hh rfl).1).r9⟩
    simp only [Bool.cond_true, List.append_nil]
    xrun [h.r12, h.rbx, sx_ofNat (x := 136 * g) (by omega_using [hg]), sx_ofNat (x := 3360 * g) (by omega_using [hg]), sx_ofNat (x := oWork) (by decide)]

abbrev fRd (σ : State) (m : Nat) (hb w : Bool) (g : Nat) : List Region := ⟨sd σ + BitVec.ofNat 64 (136 * g), 34 * nS w⟩ :: ahR (mf hb m) σ
abbrev fWr (σ : State) (m : Nat) (hb w : Bool) (g : Nat) : List Region := ⟨at' σ (3360 * g), 840 * nS w⟩ :: ⟨at' σ oWork, 2368⟩ :: ahW (mf hb m) σ

omit hp in
theorem cov_app {A B A' B' : List Region} (h : Covers A A') (h' : Covers B B') : Covers (A ++ B) (A' ++ B') := fun a n ⟨r, hr, hc⟩ => by
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨r', hr', hc'⟩ := h a n ⟨r, hr, hc⟩; exact ⟨r', List.mem_append_left _ hr', hc'⟩
  · obtain ⟨r', hr', hc'⟩ := h' a n ⟨r, hr, hc⟩; exact ⟨r', List.mem_append_right _ hr', hc'⟩

omit hp in
theorem mem_opt {hb : Bool} {r : Region} {f : Nat → State → List Region} (h0 : f 0 σ = []) (h : r ∈ f (mf hb m) σ) : r ∈ f m σ := by
  cases hb
  · rw [show mf false m = 0 from rfl, h0] at h; exact absurd h List.not_mem_nil
  · exact h

theorem fcov {hb w : Bool} {g : Nat} {s : State} (h : PC σ m N H (4 * g) 0 s) (hg : 4 * g + nS w ≤ 8) :
    Covers (fRd σ m hb w g ++ fWr σ m hb w g) (s.rd ++ s.wr) ∧ Covers (fWr σ m hb w g) s.wr := by
  rw [h.rd, h.wr, hp.rd, hp.wr]
  have z : ∀ r : Region, ∃ off, r.base = r.base + BitVec.ofNat 64 off ∧ off + r.len ≤ r.len := fun r => ⟨0, (BitVec.add_zero _).symm, by omega_using []⟩
  have W : Covers (fWr σ m hb w g) (aR σ m N :: scrR σ :: ahW m σ) := Covers.of_sub fun r hr => by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨scrR σ, by simp, 3360 * g, rfl, by simp only; omega_using [hg]⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨scrR σ, by simp, oWork, rfl, by simp only [oWork]; omega_using []⟩
    · exact ⟨r, by simp [mem_opt (f := ahW) rfl hr], z r⟩
  exact ⟨cov_app (Covers.of_sub fun r hr => by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨sdR σ, by simp, 136 * g, rfl, by simp only; omega_using [hg]⟩
    · exact ⟨r, by simp [mem_opt (f := ahR) rfl hr], z r⟩) W, W⟩

theorem f_pre {hb w : Bool} {g : Nat} {s : State} (h : ArgF σ m N H hb g s) (hh : hb = true → m ≠ 0) (hg : 4 * g + nS w ≤ 8) :
    (shK w (mf hb m)).clear.pre (s.callEntry.withRegions (fRd σ m hb w g) (fWr σ m hb w g)) := by
  have kO : (below (s.gpr .rsp) 24).Disjoint ⟨at' σ (3360 * g), 840 * nS w⟩ := by
    rw [h.pc.rsp]; exact hp.stk_scr.sub_right (sub_scr (by omega_using [hg]))
  have kW : (below (s.gpr .rsp) 24).Disjoint ⟨at' σ oWork, 2368⟩ := by
    rw [h.pc.rsp]; exact hp.stk_scr.sub_right (sub_scr (by decide))
  have kS : (below (s.gpr .rsp) 24).Disjoint ⟨sd σ + BitVec.ofNat 64 (136 * g), 34 * nS w⟩ := by
    rw [h.pc.rsp]; exact hp.stk_sd.sub_right (sub_sd (by omega_using [hg]))
  have kT : m ≠ 0 → (below (s.gpr .rsp) 24).Disjoint (stR σ) ∧ (below (s.gpr .rsp) 24).Disjoint (datR σ m) := fun h0 => by
    rw [h.pc.rsp]; exact ⟨(hp.hs h0).st (stkR σ) (by simp), ((hp.hs h0).dat (stkR σ) (by simp)).symm⟩
  have aO : Region.Sub ⟨at' σ (3360 * g), 840 * nS w⟩ (scrR σ) := sub_scr (by omega_using [hg])
  have aW : Region.Sub ⟨at' σ oWork, 2368⟩ (scrR σ) := sub_scr (by decide)
  have aS : Region.Sub ⟨sd σ + BitVec.ofNat 64 (136 * g), 34 * nS w⟩ (sdR σ) := sub_sd (by omega_using [hg])
  have dOW : Region.Disjoint ⟨at' σ (3360 * g), 840 * nS w⟩ ⟨at' σ oWork, 2368⟩ :=
    Offset.disjoint _ (.inl (by simp only [oWork]; omega_using [hg])) (by omega_using [hg]) (by decide)
  refine ⟨?_, VG.Proof.MlKem.X86_64.clear_callee s fun r hr => ?_⟩
  · simp only [shK, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr, ahR, ahW,
      ce_gpr' s (by decide : Reg.rdi ≠ .rsp), ce_gpr' s (by decide : Reg.rsi ≠ .rsp), ce_gpr' s (by decide : Reg.rdx ≠ .rsp),
      ce_gpr' s (by decide : Reg.rcx ≠ .rsp), ce_gpr' s (by decide : Reg.r8 ≠ .rsp), ce_gpr' s (by decide : Reg.r9 ≠ .rsp),
      h.rdi, h.rsi, h.rdx, h.rcx, h.r8, h.r9]
    have hm := hp.m_le
    refine ⟨by cases hb <;> rfl, by cases hb <;> rfl, (hp.sd_scr.sub_left aS).sub_right aO, (hp.sd_scr.sub_left aS).sub_right aW, dOW,
      ret_disj24 s kO, ret_disj24 s kW, trivial, by cases hb <;> simp only [mf, Bool.cond_true, Bool.cond_false] <;> omega_using [hm], fun h0 => ?_⟩
    cases hb
    · exact absurd rfl h0
    · have hS := hp.hs h0
      refine ⟨fun r hr => ?_, (hS.dat (scrR σ) (by simp)).sub_right aO, (hS.dat (scrR σ) (by simp)).sub_right aW⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact (hS.st (sdR σ) (by simp)).sub_left aS
      · exact (hS.st (scrR σ) (by simp)).sub_left aO
      · exact (hS.st (scrR σ) (by simp)).sub_left aW
      · exact hS.st (datR σ m) (by simp)
      · exact ret_disj24 s (kT h0).1
  · cases hb
    · simp only [fRd, fWr, ahR, ahW, mf, Bool.cond_false, ite_true, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      exacts [kS, kO, kW]
    · have h0 := hh rfl
      simp only [fRd, fWr, mf, Bool.cond_true, mem_ahR h0, mem_ahW h0, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      exacts [kS, (kT h0).2, kO, kW, (kT h0).1]

/-- `PC` after a call that writes the output of the seeds from `F` to `F'`, the working space, the stack and, if the
data is absorbed, the sponge's state. -/
theorem PC.fill {F F' : Nat} (hF : F ≤ F') (hF' : F' ≤ 8) {H' : Bool} {s s' : State} (h : PC σ m N H F 0 s) (hrd : s'.rd = s.rd)
    (hwr : s'.wr = s.wr) (hg : ∀ r ∈ calleeSaved, s'.gpr r = s.gpr r)
    (hf : Frame ([⟨at' σ (840 * F), 840 * (F' - F)⟩, ⟨at' σ oWork, 2368⟩, stkR σ] ++ ahW m σ) s.mem s'.mem) (hS : SP σ m H' s'.mem)
    (hb : ∀ k < F', F ≤ k → lo' m ≤ k → ∀ p < 840, s'.mem (at' σ (840 * k + p)) = xofByte (B σ k) p) : PC σ m N H' F' 0 s' := by
  have hd : ∀ a n, a + n ≤ 840 * F ∨ 9088 ≤ a ∧ a + n ≤ 9216 →
      ∀ r ∈ [⟨at' σ (840 * F), 840 * (F' - F)⟩, ⟨at' σ oWork, 2368⟩, stkR σ] ++ ahW m σ, Region.Disjoint ⟨at' σ a, n⟩ r := by
    intro a n han r hr
    have hs : Region.Sub ⟨at' σ a, n⟩ (scrR σ) := sub_scr (by omega_using [han, hF, hF'])
    rcases List.mem_append.mp hr with hr | hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact Offset.disjoint _ (by omega_using [han, hF, hF']) (by omega_using [han, hF, hF']) (by omega_using [hF, hF'])
      · exact Offset.disjoint _ (by simp only [oWork]; omega_using [han, hF, hF']) (by omega_using [han, hF, hF']) (by decide)
      · exact (hp.stk_scr.sub_right hs).symm
    · by_cases h0 : m = 0
      · rw [ahW, ite_eq_left h0] at hr; exact absurd hr List.not_mem_nil
      · rw [mem_ahW h0] at hr
        rw [List.mem_singleton.mp hr]
        exact ((hp.hs h0).st (scrR σ) (by simp)).sub_left hs
  have a := h
  refine ⟨hrd.trans a.rd, hwr.trans a.wr, by rw [hg .rbx (by decide), a.rbx], by rw [hg .r12 (by decide), a.r12],
    by rw [hg .r13 (by decide), a.r13], by rw [hg .rsp (by decide), a.rsp], by rw [hg .rbp (by decide), a.rbp],
    by rw [hg .r15 (by decide), a.r15], fun i hi => ?_, a.frame.trans (hf.sub fun r hr => ?_), hS,
    fun k hk hlk p hp' => ?_, by rw [hg .r14 (by decide), a.r14], fun k hk => absurd hk (by omega_using [])⟩
  · rw [hf.readW (Region.contains_self _ _) (hd _ _ (by simp only [oSave]; omega_using [hi])) (by decide)]
    exact a.saved i hi
  · rcases List.mem_append.mp hr with hr | hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact ⟨scrR σ, by simp, sub_scr (by omega_using [hF, hF'])⟩
      · exact ⟨scrR σ, by simp, sub_scr (by decide)⟩
      · exact ⟨stkR σ, by simp, fun _ h => h⟩
    · exact ⟨r, List.mem_append_right _ hr, fun _ h => h⟩
  · by_cases hk' : k < F
    · rw [← a.buf k hk' hlk p hp']
      have := hf.bytes (R := ⟨at' σ (840 * k), 840⟩) (hd _ _ (by omega_using [hk'])) (by simp) hp'
      simpa only [at', Offset.add_add] using this
    · exact hb k hk (Nat.le_of_not_lt hk') hlk p hp'

omit hp in
/-- A state apart from the return address that a call pushes. -/
theorem ce_stateAt {s : State} {p : Addr} (h : (below (s.gpr .rsp) 24).Disjoint ⟨p, 200⟩) : stateAt s.callEntry.mem p = stateAt s.mem p :=
  Proof.Sha3.stateAt_congr fun i hi => by
    have e := congrArg (List.getD · i 0) (ce_bytesAt24 s (n := 200) (by decide) h)
    simp only [VG.Proof.MlKem.bytesAt_getD _ _ hi] at e
    exact e

/-- The data to absorb, as at entry. -/
theorem dat_bytes (h0 : m ≠ 0) {s : State} (h : Frame ([aR σ m N, scrR σ, stkR σ] ++ ahW m σ) σ.mem s.mem) :
    bytesAt s.mem (σ.gpr .r8) (136 * m) = bytesAt σ.mem (σ.gpr .r8) (136 * m) := by
  have hm := hp.m_le
  exact bytesAt_frame h (fr_mem (hp.hs h0).dat fun _ => (hp.hs h0).st (datR σ m) (by simp)) (by omega_using [hm])

theorem fcall_ok {hb w fast : Bool} {n : String} {g : Nat} (hg : 4 * g + nS w ≤ 8) (hh : hb = true → m ≠ 0 ∧ g = 0 ∧ H = false) {s : State}
    (h : ArgF σ m N H hb g s) : WP isa (.call n (shake34 w fast)) s (PC σ m N (H || hb) (4 * g + nS w) 0) := by
  have hh0 : hb = true → m ≠ 0 := fun h => (hh h).1
  have hcv := fcov hp (hb := hb) h.pc hg
  refine WP.call VG.Proof.Sha3.X86_64.Shake34.correct (sh_nosp w fast) (by have := sh_depth w fast; omega_using [this]) (f_pre hp h hh0 hg) hcv.1 hcv.2
    fun s₃ hrd hwr hcs hf _ ⟨s₃', hm₃, hg₃, hpost⟩ => ?_
  replace hf : Frame (fWr σ m hb w g ++ [below (s.gpr .rsp) 16]) s.mem s₃.mem := hf.sub fun r hr => (List.mem_append.mp hr).elim
    (fun hr => ⟨r, List.mem_append_left _ hr, fun _ h => h⟩) fun hr => ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by
      rw [List.mem_singleton.mp hr]; exact below_sub (by have := sh_depth w fast; omega_using [this]) (by decide)⟩
  rw [h.pc.rsp] at hf
  have hF : Frame ([⟨at' σ (840 * (4 * g)), 840 * (4 * g + nS w - 4 * g)⟩, ⟨at' σ oWork, 2368⟩, stkR σ] ++ ahW m σ) s.mem s₃.mem :=
    hf.sub fun r hr => by
      rw [show 840 * (4 * g) = 3360 * g by omega_using [], Nat.add_sub_cancel_left]
      rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨_, List.mem_cons_self, fun _ h => h⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨⟨at' σ oWork, 2368⟩, by simp, fun _ h => h⟩
        · exact ⟨r, List.mem_append_right _ (mem_opt (f := ahW) rfl hr), fun _ h => h⟩
      · rw [List.mem_singleton.mp hr]; exact ⟨stkR σ, by simp, below_le (by decide)⟩
  replace hpost : (shK w (mf hb m)).post (s.callEntry.withRegions (fRd σ m hb w g) (fWr σ m hb w g)) s₃' := hpost
  simp only [shK, State.withRegions_gpr, State.withRegions_mem, ce_gpr' s (by decide : Reg.rdi ≠ .rsp), ce_gpr' s (by decide : Reg.rsi ≠ .rsp),
    ce_gpr' s (by decide : Reg.rcx ≠ .rsp), h.rdi, h.rsi, h.rcx, hm₃] at hpost
  refine h.pc.fill hp (Nat.le_add_right _ _) hg hrd hwr hcs hF ?_ fun k hk hk' hlk p hp' => ?_
  · cases hb
    · rw [Bool.or_false]
      refine h.pc.st.congr fun h0 => stateAt_frame hf fun r hr => ?_
      simp only [fWr, ahW, mf, Bool.cond_false, ite_true, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      have hS := fr_st hp (r := scrR σ) (by simp) h0
      rcases hr with rfl | rfl | rfl
      · exact hS.sub_right (sub_scr (by omega_using [hg]))
      · exact hS.sub_right (sub_scr (by decide))
      · exact (fr_st hp (r := stkR σ) (by simp) h0).sub_right (below_le (by decide))
    · obtain ⟨h0, -, rfl⟩ := hh rfl
      intro _ msg h1 h2
      have kT : (below (s.gpr .rsp) 24).Disjoint (stR σ) ∧ (below (s.gpr .rsp) 24).Disjoint (datR σ m) := by
        rw [h.pc.rsp]; exact ⟨(hp.hs h0).st (stkR σ) (by simp), ((hp.hs h0).dat (stkR σ) (by simp)).symm⟩
      have hm := hp.m_le
      have e := hpost.2 h0
      simp only [Bool.cond_true, absK, State.withRegions_gpr, State.withRegions_mem, ce_gpr' s (by decide : Reg.rcx ≠ .rsp),
        ce_gpr' s (by decide : Reg.r8 ≠ .rsp), h.rcx, h.r8, mf] at e
      rw [ce_stateAt kT.1, ce_bytesAt24 s (p := σ.gpr .r8) (n := 136 * m) (by omega_using [hm]) kT.2, dat_bytes hp h0 h.pc.frame, h.pc.st.old h0] at e
      exact repr_abs h1 h2 (VG.Proof.MlKem.bytesAt_length _ _ _) e
  · obtain ⟨j, rfl⟩ : ∃ j, k = 4 * g + j := ⟨k - 4 * g, by omega_using [hk']⟩
    have e := hpost.1 j (by omega_using [hk]) (by
      cases hb
      · exact .inr rfl
      · obtain ⟨h0, rfl, _⟩ := hh rfl
        rw [lo_pos h0] at hlk; exact .inl (by omega_using [hlk])) p hp'
    simp only [at', Offset.add_add] at e
    rw [show 136 * g + 34 * j = 34 * (4 * g + j) by omega_using [], show 3360 * g + (840 * j + p) = 840 * (4 * g + j) + p by omega_using [],
      ce_bytesAt24 s (n := 34) (by decide) (sdk hp (by omega_using [hk, hg]) h.pc.rsp), seed_bytes hp (by omega_using [hk, hg]) h.pc.frame] at e
    exact e

theorem fill_ok {hb w fast : Bool} {g : Nat} (hg : 4 * g + nS w ≤ 8) (hh : hb = true → m ≠ 0 ∧ g = 0 ∧ H = false) {s : State}
    (h : PC σ m N H (4 * g) 0 s) (hs : hb = true → Sp3 σ s) : WP isa (fill w hb g fast) s (PC σ m N (H || hb) (4 * g + nS w) 0) :=
  WP.seq (WP.mono (fargs_ok hp (by cases w <;> simp only [nS, Bool.cond_true, Bool.cond_false] at hg <;> omega_using [hg]) h
    fun e => ⟨(hh e).1, hs e⟩) fun _ h' => fcall_ok hp hg hh h')

/-! ## The data absorbed on its own -/

/-- The arguments of `vg_keccak_absorb_scratch`. -/
structure ArgA (σ : State) (m : Nat) (N : Count) (s : State) : Prop where
  pc : PC σ m N false 0 0 s
  rdi : s.gpr .rdi = σ.gpr .rcx
  rsi : s.gpr .rsi = 136
  rdx : s.gpr .rdx = 0
  rcx : s.gpr .rcx = σ.gpr .r8
  r8 : s.gpr .r8 = BitVec.ofNat 64 (136 * m)
  r9 : s.gpr .r9 = at' σ oWork

omit hp in
theorem len_eq : ∀ m ≤ 5, ((BitVec.setWidth 64 (5 : BitVec 32) - BitVec.ofNat 64 (5 - m)) <<< 3 +
    (BitVec.setWidth 64 (5 : BitVec 32) - BitVec.ofNat 64 (5 - m)) <<< 3 <<< 4 : BitVec 64) = BitVec.ofNat 64 (136 * m) := by
  decide

theorem aargs_ok (h0 : m ≠ 0) {s : State} (h : PC σ m N false 0 0 s) (hs : Sp3 σ s) : WP isa (.block absArgs) s (ArgA σ m N) := by
  refine WP.mono (WP.keep [.rdi, .rsi, .rdx, .rcx, .r8, .r9, .rax] (Q := fun s' => s'.mem = s.mem ∧ s'.gpr .rdi = σ.gpr .rcx ∧
      s'.gpr .rsi = 136 ∧ s'.gpr .rdx = 0 ∧ s'.gpr .rcx = σ.gpr .r8 ∧
      s'.gpr .r8 = (BitVec.setWidth 64 (5 : BitVec 32) - BitVec.ofNat 64 (5 - m)) <<< 3 +
        (BitVec.setWidth 64 (5 : BitVec 32) - BitVec.ofNat 64 (5 - m)) <<< 3 <<< 4 ∧ s'.gpr .r9 = at' σ oWork) ?_ (by rfl))
    fun _ ⟨⟨hm, a, b, c, d, e, f⟩, k⟩ => ⟨h.keep hm k (by decide), a, b, c, d, e.trans (len_eq m hp.m_le), f⟩
  unfold absArgs
  xrun [hs .rcx (by simp), hs .r8 (by simp), hs .r9 (by simp), (hp.hs h0).r9, h.rbx, sx_ofNat (x := oWork) (by decide)]

abbrev aRd (σ : State) (m : Nat) : List Region := [datR σ m]
abbrev aWr (σ : State) : List Region := [stR σ, ⟨at' σ oWork, 640⟩]

theorem acov (h0 : m ≠ 0) {s : State} (h : PC σ m N false 0 0 s) :
    Covers (aRd σ m ++ aWr σ) (s.rd ++ s.wr) ∧ Covers (aWr σ) s.wr := by
  rw [h.rd, h.wr, hp.rd, hp.wr, mem_ahR h0, mem_ahW h0]
  refine ⟨Covers.of_sub fun r hr => ?_, Covers.of_sub fun r hr => ?_⟩ <;>
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  · rcases hr with rfl | rfl | rfl
    · exact ⟨datR σ m, by simp, 0, (BitVec.add_zero _).symm, by omega_using []⟩
    · exact ⟨stR σ, by simp, 0, (BitVec.add_zero _).symm, by omega_using []⟩
    · exact ⟨scrR σ, by simp, oWork, rfl, by simp only [oWork]; omega_using []⟩
  · rcases hr with rfl | rfl
    · exact ⟨stR σ, by simp, 0, (BitVec.add_zero _).symm, by omega_using []⟩
    · exact ⟨scrR σ, by simp, oWork, rfl, by simp only [oWork]; omega_using []⟩

omit hp in
theorem stk8 (s : State) {R : Region} (h : (below (s.gpr .rsp) 24).Disjoint R) : Region.Disjoint ⟨s.callEntry.gpr .rsp - 8, 8⟩ R :=
  (stk_disj24' s h).sub_left (Offset.sub_below _ (a := 8) (b := 16) (by decide) (by decide))

theorem a_pre (h0 : m ≠ 0) {s : State} (h : ArgA σ m N s) :
    Proof.Sha3.absorbX86_64.pre (s.callEntry.withRegions (aRd σ m) (aWr σ)) := by
  have hS := hp.hs h0
  have hm := hp.m_le
  have aW : Region.Sub ⟨at' σ oWork, 640⟩ (scrR σ) := sub_scr (by decide)
  have kT : (below (s.gpr .rsp) 24).Disjoint (stR σ) := by rw [h.pc.rsp]; exact hS.st (stkR σ) (by simp)
  have kD : (below (s.gpr .rsp) 24).Disjoint (datR σ m) := by rw [h.pc.rsp]; exact (hS.dat (stkR σ) (by simp)).symm
  have kW : (below (s.gpr .rsp) 24).Disjoint ⟨at' σ oWork, 640⟩ := by rw [h.pc.rsp]; exact hp.stk_scr.sub_right aW
  simp only [Proof.Sha3.absorbX86_64, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr,
    ce_gpr' s (by decide : Reg.rdi ≠ .rsp), ce_gpr' s (by decide : Reg.rsi ≠ .rsp), ce_gpr' s (by decide : Reg.rdx ≠ .rsp),
    ce_gpr' s (by decide : Reg.rcx ≠ .rsp), ce_gpr' s (by decide : Reg.r8 ≠ .rsp), ce_gpr' s (by decide : Reg.r9 ≠ .rsp),
    h.rdi, h.rsi, h.rdx, h.rcx, h.r8, h.r9, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 136 * m < 2 ^ 64 by omega_using [hm])]
  exact ⟨trivial, trivial, (hS.st (scrR σ) (by simp)).symm.sub_right aW, hS.st (datR σ m) (by simp), (hS.dat (scrR σ) (by simp)).sub_right aW,
    ret_disj24 s kT, ret_disj24 s kW, stk8 s kT, stk8 s kD, stk8 s kW, by decide, by decide⟩

omit hp in
theorem ab_nosp : NoSp Impl.Sha3.X86_64.Stream.absorb := nosp_of (by decide +kernel)
omit hp in
theorem ab_depth : Impl.Sha3.X86_64.Stream.absorb.depth = 1 := by decide +kernel

theorem acall_ok (h0 : m ≠ 0) {s : State} (h : ArgA σ m N s) :
    WP isa (.call "vg_keccak_absorb_scratch" Impl.Sha3.X86_64.Stream.absorb) s (PC σ m N true 0 0) := by
  have hcv := acov hp h0 h.pc
  have hS := hp.hs h0
  have hm := hp.m_le
  refine WP.call VG.Proof.Sha3.X86_64.Stream.Absorb.absorb_correct ab_nosp (by rw [ab_depth]; decide) (a_pre hp h0 h) hcv.1 hcv.2
    fun s₃ hrd hwr hcs hf _ ⟨s₃', hm₃, hg₃, hpost⟩ => ?_
  rw [ab_depth, h.pc.rsp] at hf
  have kT : (below (s.gpr .rsp) 24).Disjoint (stR σ) := by rw [h.pc.rsp]; exact hS.st (stkR σ) (by simp)
  have kD : (below (s.gpr .rsp) 24).Disjoint (datR σ m) := by rw [h.pc.rsp]; exact (hS.dat (stkR σ) (by simp)).symm
  refine h.pc.fill hp (Nat.le_refl _) (by decide) hrd hwr hcs (hf.sub fun r hr => ?_) ?_ fun k hk => absurd hk (Nat.not_lt_zero _)
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [mem_ahW h0]
    rcases hr with rfl | rfl | rfl
    · exact ⟨stR σ, by simp, fun _ h => h⟩
    · exact ⟨⟨at' σ oWork, 2368⟩, by simp, by simpa using Offset.sub_base (at' σ oWork) (d := 0) (n := 640) (k := 2368) (by decide)⟩
    · exact ⟨stkR σ, by simp, below_le (by decide)⟩
  · intro _ msg h1 h2
    have e := hpost.1 msg
    simp only [State.withRegions_gpr, State.withRegions_mem, ce_gpr' s (by decide : Reg.rdi ≠ .rsp), ce_gpr' s (by decide : Reg.rsi ≠ .rsp),
      ce_gpr' s (by decide : Reg.rdx ≠ .rsp), ce_gpr' s (by decide : Reg.rcx ≠ .rsp), ce_gpr' s (by decide : Reg.r8 ≠ .rsp),
      h.rdi, h.rsi, h.rdx, h.rcx, h.r8, hm₃, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 136 * m < 2 ^ 64 by omega_using [hm]), Spec.Sha3.Repr,
      ce_stateAt kT, ce_bytesAt24 s (show 136 * m < 2 ^ 64 by omega_using [hm]) kD, dat_bytes hp h0 h.pc.frame, h.pc.st.old h0] at e
    exact e h1 h2.symm

/-- `fills`: the data absorbed, and the output of the seeds. -/
theorem fills_ok {w : Option Bool} {s : State} (h : PC σ m N false 0 0 s) (hs : Sp3 σ s) :
    WP isa (fills (m != 0) N w) s (PC σ m N (m != 0) (nF N w) 0) := by
  have hh : (m != 0) = true → m ≠ 0 ∧ 0 = 0 ∧ false = false := fun e => ⟨by simpa using e, rfl, rfl⟩
  rcases w with _ | _ | _
  · by_cases h0 : m = 0
    · subst h0; exact WP.block_nil h
    · rw [show (m != 0) = true by simpa using h0]
      exact WP.seq (WP.mono (aargs_ok hp h0 h hs) fun _ h' => acall_ok hp h0 h')
  · cases N
    · have := fill_ok hp (w := false) (fast := false) (g := 0) (by decide) hh h fun _ => hs
      rw [Bool.false_or] at this; exact this
    exact WP.seq (WP.mono (fill_ok hp (w := false) (fast := false) (g := 0) (by decide) hh h fun _ => hs) fun _ h' => by
      have := fill_ok hp (hb := false) (w := false) (fast := false) (g := 1) (by decide) (fun e => absurd e (by decide)) h' (fun e => absurd e (by decide))
      rw [Bool.or_false] at this; exact this)
  · cases N
    · have := fill_ok hp (w := false) (fast := true) (g := 0) (by decide) hh h fun _ => hs
      rw [Bool.false_or] at this; exact this
    · have := fill_ok hp (w := true) (fast := false) (g := 0) (by decide) hh h fun _ => hs
      rw [Bool.false_or] at this; exact this

/-! ## The function -/

theorem in_scr {a n : Nat} (h : a + n ≤ 9216) : InRegions σ.wr (at' σ a) n := by
  rw [hp.wr]; exact ⟨scrR σ, by simp, Offset.contains_base _ h (by omega_using [h])⟩

theorem pro_ok : WP isa (.block pro) σ fun s => PC σ m N false 0 0 s ∧ Sp3 σ s := by
  rw [show pro = [.store (at_ .rdx 9088) .rbx, .store (at_ .rdx 9096) .r12, .store (at_ .rdx 9104) .r13,
    .store (at_ .rdx 9112) .r14, .mov .rbx (.reg .rdx), .mov .r12 (.reg .rdi), .mov .r13 (.reg .rsi), .mov32 .r14 (.imm 1)] from rfl]
  refine WP.mono (WP.keep [.rbx, .r12, .r13, .r14] (Q := fun s =>
      s.mem = (((σ.mem.writeW (at' σ 9088) (σ.gpr .rbx)).writeW (at' σ 9096) (σ.gpr .r12)).writeW (at' σ 9104)
          (σ.gpr .r13)).writeW (at' σ 9112) (σ.gpr .r14) ∧
        s.gpr .rbx = scr σ ∧ s.gpr .r12 = sd σ ∧ s.gpr .r13 = aP σ ∧ s.gpr .r14 = 1)
    (by xrun [in_scr hp (a := 9088) (n := 8) (by omega_using []), in_scr hp (a := 9096) (n := 8) (by omega_using []),
      in_scr hp (a := 9104) (n := 8) (by omega_using []), in_scr hp (a := 9112) (n := 8) (by omega_using [])])
    (by decide)) fun s1 ⟨⟨hm1, hbx, h12, h13, h14⟩, k1⟩ => ?_
  have hin : ∀ a, a + 8 ≤ 9216 → (scrR σ).Contains (at' σ a) (64 / 8) := fun a ha =>
    Offset.contains_base _ (by omega_using [ha]) (by omega_using [ha])
  have hf : Frame [scrR σ] σ.mem s1.mem := by
    rw [hm1]
    exact (((((Frame.refl _ _).writeW (by simp) _ (hin 9088 (by omega_using []))).writeW (by simp) _
      (hin 9096 (by omega_using []))).writeW (by simp) _ (hin 9104 (by omega_using []))).writeW (by simp) _
      (hin 9112 (by omega_using [])))
  refine ⟨⟨k1.2.1, k1.2.2, hbx, h12, h13,
      k1.gpr (by decide), k1.gpr (by decide), k1.gpr (by decide), fun i hi => ?_, hf.sub fun r hr => ⟨r, by rw [List.mem_singleton.mp hr]; simp, fun _ h => h⟩,
      fun h0 => stateAt_frame hf fun r hr => ?_, fun k hk => absurd hk (by omega_using []),
      by rw [h14]; rfl, fun k hk => absurd hk (by omega_using [])⟩, fun r hr => k1.gpr (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> decide)⟩
  · rw [hm1]
    rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      simp (disch := omega_using []) only [oSave, Mem.readW_writeW_self64, VG.Proof.MlKem.X86_64.S4.rd64_off, Nat.reduceMul, Nat.reduceAdd] <;> rfl
  · rw [List.mem_singleton.mp hr]; exact fr_st hp (r := scrR σ) (by simp) h0

theorem epi_ok {F : Nat} {s : State} (h : PC σ m N (m != 0) F N.num s) : WP isa (.block epi) s fun s' => (gK m N).post σ s' ∧ gprPreserved σ s' := by
  have hin : ∀ a, a + 8 ≤ 9216 → InRegions (s.rd ++ s.wr) (at' σ a) 8 := fun a ha => by
    rw [h.rd, h.wr]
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
  refine ⟨⟨?_, fun k hk hlk e => ?_, by rw [hm]; exact h.st⟩, fun r hr => ?_, ?_⟩
  · rw [hax, h.r14, okN]
    split <;> rfl
  · rw [hm]; exact h.polys k hk hlk e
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
    exact h.frame.readW (Region.contains_self _ _) (fr_mem (R := retR σ) (by
      simpa using ⟨hp.ret_a, hp.ret_scr, Offset.base_disjoint_below (σ.gpr .rsp) (n := 24) (k := 8) (by omega_using [])⟩)
        fun h0 => (hp.hs h0).st (retR σ) (by simp))
      (by decide)

end

theorem rejs_noMx (w : Option Bool) (h : Bool) (N : Count) : (rejs w h N).allInstrs (fun i => !loadsMxcsr i) = true := by
  family_decide (rcases w with _ | _ | _ <;> cases h <;> cases N) => decide +kernel

theorem gcorrect {m : Nat} {N : Count} {w : Option Bool} (σ : State) (hp : (gK m N).pre σ) :
    ∃ t s', Exec isa (rejs w (m != 0) N) σ t s' ∧ abiPreserved σ s' ∧ (gK m N).post σ s' := by
  have hp : Pre σ m N := hp
  obtain ⟨t, s', he, hF⟩ := WP.seq (WP.mono (pro_ok hp) fun _ h₀ => WP.seq (WP.mono (fills_ok hp (w := w) h₀.1 h₀.2) fun _ h₁ =>
    WP.seq (WP.mono (steps_ok hp (Nat.le_refl _) h₁) fun _ h₂ => epi_ok hp h₂)))
  exact ⟨t, s', he, abiPreserved_of_exec (rejs_noMx w _ _) he hF.2, hF.1⟩

/-- `rej8`'s result. -/
theorem okN_zero (σ : State) : BitVec.ofNat 32 (okN σ 0 8) =
    if (List.range 8).all fun k => (rnFold [] (G (seed4 σ.mem (σ.gpr .rdi) k) 1008)).length == 256 then 1 else 0 := by
  have e : ∀ k, (decide (k < lo' 0) || (L σ k).length == 256) = ((L σ k).length == 256) := fun k => by
    rw [decide_eq_false (by rw [lo_zero]; exact Nat.not_lt_zero _), Bool.false_or]
  unfold okN
  simp only [e]
  split <;> rfl

theorem correct {w : Option Bool} (σ : State) (hs : r8K.pre σ) :
    ∃ t s', Exec isa (rej8 w) σ t s' ∧ abiPreserved σ s' ∧ r8K.post σ s' := by
  obtain ⟨t, s', he, ha, h⟩ := gcorrect (m := 0) (N := .eight) (w := w) σ (pre_of hs)
  exact ⟨t, s', he, ha, h.1.trans (okN_zero σ), fun k hk => h.2.1 k hk (Nat.zero_le _)⟩

/-! ## Constant time -/

/-- Two runs, each in `I` from its entry state. -/
abbrev RR (m : Nat) (N : Count) (I : State → State → Prop) := Rel2 (gK m N).pre (gK m N).pub I

variable {m : Nat} {N : Count} {H : Bool}

theorem pub_B {σ₁ σ₂ : State} (h : (gK m N).pub σ₁ σ₂) {k : Nat} (hk : k < 8) : B σ₁ k = B σ₂ k := by
  simp only [B, seed4]
  rw [← VG.Proof.MlKem.bytesAt_slice σ₁.mem (sd σ₁) (show 34 * k + 34 ≤ 272 by omega_using [hk]),
    ← VG.Proof.MlKem.bytesAt_slice σ₂.mem (sd σ₂) (show 34 * k + 34 ≤ 272 by omega_using [hk]), h.1.2.2.2.2]

/-- The registers that hold the pointers agree. -/
theorem pc_regs {F K : Nat} {x y : State} (h : RR m N (fun σ s => PC σ m N H F K s) x y) : ∀ r ∈ [Reg.r12, .r13, .rbx], x.gpr r = y.gpr r := by
  obtain ⟨σ₁, σ₂, _, _, hq, h₁, h₂⟩ := h
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · rw [h₁.r12, h₂.r12]; exact hq.1.1
  · rw [h₁.r13, h₂.r13]; exact hq.1.2.1
  · rw [h₁.rbx, h₂.rbx]; exact hq.1.2.2.1

theorem nil_ct {P : State → State → Prop} : RelCT isa P (.block []) fun _ _ => True := taintRel [] nil_regs (by taint_decide)

theorem rcx_pub {σ₁ σ₂ : State} (hq : (gK m N).pub σ₁ σ₂) {hb : Bool} (hh : hb = true → m ≠ 0) :
    (bif hb then σ₁.gpr .rcx else scr σ₁) = (bif hb then σ₂.gpr .rcx else scr σ₂) ∧
      (bif hb then σ₁.gpr .r8 else scr σ₁) = (bif hb then σ₂.gpr .r8 else scr σ₂) := by
  cases hb
  · exact ⟨hq.1.2.2.1, hq.1.2.2.1⟩
  · exact hq.2 (hh rfl)

theorem fill_ct {hb w fast : Bool} {g : Nat} (hg : 4 * g + nS w ≤ 8) (hh : hb = true → m ≠ 0 ∧ g = 0 ∧ H = false) :
    RelCT isa (RR m N fun σ s => PC σ m N H (4 * g) 0 s ∧ (hb = true → Sp3 σ s)) (fill w hb g fast) (RR m N fun σ s => PC σ m N (H || hb) (4 * g + nS w) 0 s) := by
  have hh0 : hb = true → m ≠ 0 := fun h => (hh h).1
  refine RelCT.seq (R := RR m N fun σ s => ArgF σ m N H hb g s) (relInv (Pre := (gK m N).pre) (I := fun σ s => PC σ m N H (4 * g) 0 s ∧ (hb = true → Sp3 σ s)) (I' := fun σ s => ArgF σ m N H hb g s) (fun σ s hp h => fargs_ok hp (by cases w <;> simp only [nS, Bool.cond_true, Bool.cond_false] at hg <;> omega_using [hg]) h.1
      fun e => ⟨hh0 e, h.2 e⟩)
    (by cases hb <;> exact taintRel [] nil_regs (hc := .block []) (by kernel_rfl))) (relInv (Pre := (gK m N).pre) (fun σ s hp h => fcall_ok hp hg hh h)
      (RelCT.callEx (k := (shK w (mf hb m)).clear) VG.Proof.Sha3.X86_64.Shake34.correct VG.Proof.Sha3.X86_64.Shake34.ct fun s₁ s₂ ⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩ => ?_))
  have hsp : s₁.gpr .rsp = s₂.gpr .rsp := by rw [h₁.pc.rsp, h₂.pc.rsp]; exact hq.1.2.2.2.1
  refine ⟨_, _, _, _, f_pre p₁ h₁ hh0 hg, f_pre p₂ h₂ hh0 hg, ?_, (fcov p₁ h₁.pc hg).1, (fcov p₁ h₁.pc hg).2,
    (fcov p₂ h₂.pc hg).1, (fcov p₂ h₂.pc hg).2, hsp⟩
  have hr := rcx_pub hq hh0
  simp only [Contract.clear, shK, State.withRegions_gpr, State.callEntry_rsp,
    ce_gpr' _ (by decide : Reg.rdi ≠ .rsp), ce_gpr' _ (by decide : Reg.rsi ≠ .rsp), ce_gpr' _ (by decide : Reg.rcx ≠ .rsp),
    ce_gpr' _ (by decide : Reg.r8 ≠ .rsp), ce_gpr' _ (by decide : Reg.rdx ≠ .rsp), h₁.rdi, h₂.rdi, h₁.rsi, h₂.rsi, h₁.rdx, h₂.rdx,
    h₁.rcx, h₂.rcx, h₁.r8, h₂.r8, hr.1, hr.2]
  simp only [hq.1.1, hq.1.2.2.1, sd, at', scr, hsp, and_self]

theorem absorbs_ct (h0 : m ≠ 0) : RelCT isa (RR m N fun σ s => PC σ m N false 0 0 s ∧ Sp3 σ s) absorbs (RR m N fun σ s => PC σ m N true 0 0 s) := by
  refine RelCT.seq (R := RR m N fun σ s => ArgA σ m N s) (relInv (Pre := (gK m N).pre) (fun σ s hp h => aargs_ok hp h0 h.1 h.2) (taintRel [] nil_regs (by taint_decide)))
    (relInv (Pre := (gK m N).pre) (fun σ s hp h => acall_ok hp h0 h)
      (RelCT.callEx VG.Proof.Sha3.X86_64.Stream.Absorb.absorb_correct VG.Proof.Sha3.X86_64.Stream.Absorb.absorb_ct
        fun s₁ s₂ ⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩ => ?_))
  have hsp : s₁.gpr .rsp = s₂.gpr .rsp := by rw [h₁.pc.rsp, h₂.pc.rsp]; exact hq.1.2.2.2.1
  refine ⟨_, _, _, _, a_pre p₁ h0 h₁, a_pre p₂ h0 h₂, ?_, (acov p₁ h0 h₁.pc).1, (acov p₁ h0 h₁.pc).2, (acov p₂ h0 h₂.pc).1, (acov p₂ h0 h₂.pc).2, hsp⟩
  simp only [Proof.Sha3.absorbX86_64, State.withRegions_gpr, State.callEntry_rsp,
    ce_gpr' _ (by decide : Reg.rdi ≠ .rsp), ce_gpr' _ (by decide : Reg.rsi ≠ .rsp), ce_gpr' _ (by decide : Reg.rdx ≠ .rsp),
    ce_gpr' _ (by decide : Reg.rcx ≠ .rsp), ce_gpr' _ (by decide : Reg.r8 ≠ .rsp), ce_gpr' _ (by decide : Reg.r9 ≠ .rsp),
    h₁.rdi, h₂.rdi, h₁.rsi, h₂.rsi, h₁.rdx, h₂.rdx, h₁.rcx, h₂.rcx, h₁.r8, h₂.r8, h₁.r9, h₂.r9, (hq.2 h0).1, (hq.2 h0).2,
    hq.1.2.2.1, at', scr, hsp, and_self]

theorem fills_ct {w : Option Bool} : RelCT isa (RR m N fun σ s => PC σ m N false 0 0 s ∧ Sp3 σ s) (fills (m != 0) N w)
    (RR m N fun σ s => PC σ m N (m != 0) (nF N w) 0 s) := by
  have hh : (m != 0) = true → m ≠ 0 ∧ 0 = 0 ∧ false = false := fun e => ⟨by simpa using e, rfl, rfl⟩
  have weak : ∀ {x y : State}, RR m N (fun σ s => PC σ m N false 0 0 s ∧ Sp3 σ s) x y →
      RR m N (fun σ s => PC σ m N false (4 * 0) 0 s ∧ ((m != 0) = true → Sp3 σ s)) x y :=
    fun ⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩ => ⟨σ₁, σ₂, p₁, p₂, hq, ⟨h₁.1, fun _ => h₁.2⟩, ⟨h₂.1, fun _ => h₂.2⟩⟩
  rcases w with _ | _ | _
  · by_cases h0 : m = 0
    · subst h0; exact relInv (Pre := (gK 0 N).pre) (fun σ s _ h => WP.block_nil h.1) nil_ct
    · rw [show (m != 0) = true by simpa using h0]; exact absorbs_ct h0
  · cases N
    · exact RelCT.mono (fill_ct (w := false) (fast := false) (g := 0) (by decide) hh) (fun _ _ => weak) fun _ _ h => by simp only [Bool.false_or] at h; exact h
    refine RelCT.seq (RelCT.mono (fill_ct (w := false) (fast := false) (g := 0) (by decide) hh) (fun _ _ => weak) fun _ _ h => h) ?_
    have := fill_ct (m := m) (N := .eight) (H := m != 0) (hb := false) (w := false) (fast := false) (g := 1) (by decide) (fun e => absurd e (by decide))
    exact RelCT.mono this (fun x y ⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩ => ⟨σ₁, σ₂, p₁, p₂, hq,
      ⟨by rw [Bool.false_or] at h₁; exact h₁, fun e => absurd e (by decide)⟩, ⟨by rw [Bool.false_or] at h₂; exact h₂, fun e => absurd e (by decide)⟩⟩)
      fun _ _ h => by simp only [Bool.or_false] at h; exact h
  · cases N
    · exact RelCT.mono (fill_ct (w := false) (fast := true) (g := 0) (by decide) hh) (fun _ _ => weak) fun _ _ h => by simp only [Bool.false_or] at h; exact h
    · exact RelCT.mono (fill_ct (w := true) (fast := false) (g := 0) (by decide) hh) (fun _ _ => weak) fun _ _ h => by simp only [Bool.false_or] at h; exact h

theorem scalar_ct {F K : Nat} (hF : F ≤ 8) (hK : K < N.num) (hl : lo' m ≤ K) : RelCT isa (RR m N fun σ s => PC σ m N H F K s) (scalar K) (RR m N fun σ s => Done σ m N H F K s) := by
  refine RelCT.seq (R := RR m N fun σ s => ArgS σ m N H F K s) (relInv (Pre := (gK m N).pre) (fun σ s _ h => sargs_ok hK h) (taintRel [.r12, .r13, .rbx] (fun _ _ h => pc_regs h) (hc := .block []) (by kernel_rfl)))
    (relInv (Pre := (gK m N).pre) (fun σ s hp h => scall_ok hp hF hK hl h)
      (RelCT.callEx VG.Proof.MlDsa.X86_64.Sample.RejNttShort.correct VG.Proof.MlDsa.X86_64.Sample.RejNttShort.ct
        fun s₁ s₂ ⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩ => ?_))
  have hsp : s₁.gpr .rsp = s₂.gpr .rsp := by rw [h₁.pc.rsp, h₂.pc.rsp]; exact hq.1.2.2.2.1
  refine ⟨_, _, _, _, s_pre p₁ hK hl h₁, s_pre p₂ hK hl h₂, ?_, (scov p₁ h₁.pc hK hl).1, (scov p₁ h₁.pc hK hl).2,
    (scov p₂ h₂.pc hK hl).1, (scov p₂ h₂.pc hK hl).2, hsp⟩
  simp only [rnK, State.withRegions_gpr, State.withRegions_mem, State.callEntry_rsp,
    ce_gpr' _ (by decide : Reg.rdi ≠ .rsp), ce_gpr' _ (by decide : Reg.rsi ≠ .rsp),
    ce_gpr' _ (by decide : Reg.rdx ≠ .rsp), h₁.rdi, h₂.rdi, h₁.rsi, h₂.rsi, h₁.rdx, h₂.rdx]
  rw [ce_bytesAt24 s₁ (n := 34) (by decide) (sdk p₁ (Count.lt hK) h₁.pc.rsp), ce_bytesAt24 s₂ (n := 34) (by decide) (sdk p₂ (Count.lt hK) h₂.pc.rsp),
    seed_bytes p₁ (Count.lt hK) h₁.pc.frame, seed_bytes p₂ (Count.lt hK) h₂.pc.frame, pub_B hq (Count.lt hK)]
  simp only [hq.1.1, hq.1.2.1, hq.1.2.2.1, sd, aP, at', scr, hsp, and_self]

theorem vector_ct {z : Bool} {F K : Nat} (hF : F ≤ 8) (hK : K < F) (hK8 : K < N.num) (hl : lo' m ≤ K) : RelCT isa (RR m N fun σ s => PC σ m N H F K s) (vector z K) fun _ _ => True := by
  refine RelCT.seq (R := RR m N fun σ s => ArgP σ m N H F K s) (relInv (Pre := (gK m N).pre) (fun σ s _ h => pargs_ok hK8 h) (taintRel [.r12, .r13, .rbx] (fun _ _ h => pc_regs h) (hc := .block []) (by kernel_rfl)))
    (RelCT.seq (R := RR m N fun σ s => Parsed σ m N H F K s) (relInv (Pre := (gK m N).pre) (fun σ s hp h => pcall_ok hp hF hK hK8 hl h)
      (RelCT.callEx (VG.Proof.MlDsa.X86_64.Sample.Parse.correct z) (VG.Proof.MlDsa.X86_64.Sample.Parse.ct z)
        fun s₁ s₂ ⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩ => ?_))
      (RelCT.seq (relInv (Pre := (gK m N).pre) (I' := fun σ s => Cmp σ m N H F K s) (fun _ _ _ h => cmp_ok h) (taintRel [] nil_regs (by taint_decide)))
        (RelCT.ite ?_ ?_ (taintRel [] nil_regs (by taint_decide)))))
  · intro x y ⟨σ₁, σ₂, _, _, hq, h₁, h₂⟩
    show x.zf = y.zf
    rw [h₁.zf, h₂.zf, pub_B hq (Count.lt hK8)]
  · exact RelCT.mono (scalar_ct hF hK8 hl) (fun x y ⟨⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩, _⟩ => ⟨σ₁, σ₂, p₁, p₂, hq, h₁.par.pc, h₂.par.pc⟩) fun _ _ _ => trivial
  · have hsp : s₁.gpr .rsp = s₂.gpr .rsp := by rw [h₁.pc.rsp, h₂.pc.rsp]; exact hq.1.2.2.2.1
    refine ⟨_, _, _, _, p_pre p₁ hK8 hl h₁, p_pre p₂ hK8 hl h₂, ?_, (pcov p₁ h₁.pc hK8 hl).1, (pcov p₁ h₁.pc hK8 hl).2,
      (pcov p₂ h₂.pc hK8 hl).1, (pcov p₂ h₂.pc hK8 hl).2, hsp⟩
    simp only [parK, State.withRegions_gpr, State.withRegions_mem, State.callEntry_rsp,
      ce_gpr' _ (by decide : Reg.rdi ≠ .rsp), ce_gpr' _ (by decide : Reg.rsi ≠ .rsp), h₁.rdi, h₂.rdi, h₁.rsi, h₂.rsi]
    rw [pbytes p₁ hK8 hl hK h₁.pc, pbytes p₂ hK8 hl hK h₂.pc, pub_B hq (Count.lt hK8)]
    simp only [hq.1.2.1, hq.1.2.2.1, aP, at', scr, hsp, and_self]

theorem step_ct {w : Option Bool} {K : Nat} (hK : K < N.num) (hl : lo' m ≤ K) :
    RelCT isa (RR m N fun σ s => PC σ m N H (nF N w) K s) (step w K) (RR m N fun σ s => PC σ m N H (nF N w) (K + 1) s) := by
  refine RelCT.seq (R := RR m N fun σ s => Done σ m N H (nF N w) K s) ?_ (relInv (Pre := (gK m N).pre) (fun _ _ _ h => and_ok hl h) (taintRel [] nil_regs (by taint_decide)))
  rcases w with _ | w
  · exact scalar_ct (nF_le none) hK hl
  · have hF := Nat.lt_of_lt_of_le hK (num_nF w)
    exact relInv (Pre := (gK m N).pre) (fun σ s hp h => vector_ok hp (nF_le _) hF hK hl h) (vector_ct (nF_le _) hF hK hl)

theorem steps_ct {w : Option Bool} : ∀ {n : Nat}, n ≤ N.num →
    RelCT isa (RR m N fun σ s => PC σ m N H (nF N w) 0 s) (steps w (m != 0) n) (RR m N fun σ s => PC σ m N H (nF N w) n s)
  | 0, _ => relInv (Pre := (gK m N).pre) (fun _ _ _ h => WP.block_nil h) nil_ct
  | n + 1, hn => by
    have IH := steps_ct (w := w) (n := n) (by omega_using [hn])
    by_cases hl : n < lo (m != 0)
    · have e : steps w (m != 0) (n + 1) = steps w (m != 0) n := by rw [steps, ite_eq_left hl]
      refine relInv (Pre := (gK m N).pre) (fun σ s hp h => steps_ok hp hn h) ?_
      rw [e]; exact RelCT.mono IH (fun _ _ h => h) fun _ _ _ => trivial
    · rw [steps, ite_eq_right hl]
      exact RelCT.seq IH (step_ct hn (Nat.le_of_not_lt hl))

theorem gct {w : Option Bool} : ConstantTime isa (gK m N).pre (gK m N).pub (rejs w (m != 0) N) := by
  refine relStart (Q := fun _ _ => True) (RelCT.seq (relInv (Pre := (gK m N).pre) (I' := fun σ s => PC σ m N false 0 0 s ∧ Sp3 σ s) (fun σ s hp h => by rw [h]; exact pro_ok hp)
    (taintRel [.rdi, .rsi, .rdx] (fun x y ⟨σ₁, σ₂, _, _, hq, h₁, h₂⟩ r hr => ?_) (by taint_decide)))
      (RelCT.seq fills_ct (RelCT.seq (steps_ct (Nat.le_refl _)) (taintRel [.r12, .r13, .rbx] (fun _ _ h => pc_regs h) (by taint_decide)))))
  subst h₁ h₂
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  exacts [hq.1.1, hq.1.2.1, hq.1.2.2.1]

theorem ct {w : Option Bool} : ConstantTime isa r8K.pre r8K.pub (rej8 w) := fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ =>
  gct (m := 0) (N := .eight) (w := w) s₁ s₂ t₁ t₂ s₁' s₂' (pre_of h₁) (pre_of h₂) ⟨hp, fun h => absurd rfl h⟩ e₁ e₂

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

/-- It succeeds exactly when each seed's `RejNTTPoly` finishes within the bound it samples to. -/
theorem rej8Res_iff (m : Mem) (a : Addr) :
    rej8Res m a = 1 ↔ ∀ k < 8, (Spec.MlDsa.rejNTTPoly 1008 (seed4 m a k)).isSome := by
  unfold rej8Res
  by_cases hall : ((List.range 8).all fun k => (rnFold [] (G (seed4 m a k) 1008)).length == 256) = true
  · rw [ite_eq_left hall]
    refine iff_of_true rfl fun k hk => ?_
    have hs : (rnFold [] (G (seed4 m a k) 1008)).length = 256 := by
      simpa using List.all_eq_true.mp hall k (List.mem_range.mpr hk)
    rw [rejNTT_some hs]; rfl
  · rw [ite_eq_right hall]
    refine iff_of_false (by decide) fun H => hall ?_
    refine List.all_eq_true.mpr fun k hk => ?_
    have hk' := List.mem_range.mp hk
    by_contra hn
    have hn' : (rnFold [] (G (seed4 m a k) 1008)).length ≠ 256 := by simpa using hn
    have := H k hk'
    rw [rejNTT_none (B := 1008) (by decide) (by decide) hn'] at this
    exact absurd this (by decide)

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

theorem rej8_verified {w : Option Bool} : Verified X86_64.target (rej8 w) (rejNTT8Contract X86_64.abi 24) :=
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
theorem rej8_ret {w : Option Bool} {s s' : State} {t : List Leak} (h : (rejNTT8Contract X86_64.abi 24).pre s)
    (e : Exec isa (rej8 w) s t s') : (s'.gpr .rax).setWidth 32 = rej8Res s.mem (s.gpr .rdi) := by
  obtain ⟨_, _, e', _, hq⟩ := correct s (r8_pre s h)
  obtain ⟨-, rfl⟩ := Exec.det e e'
  exact hq.1

end VG.Proof.MlDsa.X86_64.Rej8
