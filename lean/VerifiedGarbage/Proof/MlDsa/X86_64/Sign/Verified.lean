module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Sign.Sign
public import VerifiedGarbage.Proof.MlDsa.Sign.Leak
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Same
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.Inst
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.Inv
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.PhaseCCT
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.PhaseDCT
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.PhaseOCT
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.Top
public import VerifiedGarbage.Spec.MlDsa.Contract
import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Montgomery
import VerifiedGarbage.Impl.MlKem.X86_64.Frag
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.X86_64.Syms
import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.BlockTr
import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.Lit
import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.PhaseKCT
import VerifiedGarbage.Proof.MlKem.Encode
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.X86_64.Contracts
import VerifiedGarbage.Proof.Sha3.X86_64.Instances
import VerifiedGarbage.Proof.Sha3.X86_64.Round
meta import VerifiedGarbage.Impl.MlKem.X86_64.Frag
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Bitslice.Lanes
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegSetOrder
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.X86_64.Avx
meta import VerifiedGarbage.Proof.Framework.X86_64.Masked
meta import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
meta import VerifiedGarbage.Proof.Framework.X86_64.RelCT
meta import VerifiedGarbage.Proof.Framework.X86_64.Sse
meta import VerifiedGarbage.Proof.MlDsa.Arith.Zq
meta import VerifiedGarbage.Proof.MlDsa.Round.Decompose
meta import VerifiedGarbage.Proof.MlDsa.Sign.Bounds
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.BlockTr
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.PhaseCCT
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.PhaseDCT
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.PhaseKCT
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.PhaseOCT
meta import VerifiedGarbage.Proof.MlKem.Compress
meta import VerifiedGarbage.Proof.MlKem.Encode
meta import VerifiedGarbage.Proof.MlKem.Mem
meta import VerifiedGarbage.Proof.MlKem.X86_64.Contracts
meta import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
meta import VerifiedGarbage.Proof.Sha3.X86_64.Round
meta import VerifiedGarbage.Proof.Sha3.X86_64.Stream.Pad

/-! ### `MlDsa.X86_64.Sign.PhaseACT`, which only this module used -/

section

/-!
# ML-DSA signing on x86-64: `ExpandA` leaks only `ρ`

Two runs of `ExpandA` with the same `ρ` compute the same results of
`vg_mldsa_rej_ntt_poly` and `vg_mldsa_rej_ntt_poly8`, so they agree on `r15`
(`RA`), and leak the same (`expandA_tr`); so do two runs that copy `Â` from the
rows of their keys (`matrix_tr`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Sign

variable {SL : List String}

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Sign
open VG.Proof.MlDsa.Sign
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-- Two runs of `ExpandA` after `e` entries, with the same `r15`. -/
abbrev RA (p : Params) (D : Nat) (SL : List String) (e : Nat) : State → State → Prop :=
  RR p D SL (fun σ s => IA p D SL σ e s) fun x y => x.gpr .r15 = y.gpr .r15

private theorem setB2_blockOk (o o' v w : Nat) :
    blockOk [.rbx] (setB (sc o) v ++ setB (sc o') w) = true := by
  unfold setB
  rcases VG.Proof.MlKem.X86_64.loadImm_cases .rax (BitVec.ofNat 32 v) with h | ⟨_, h⟩ <;>
    rcases VG.Proof.MlKem.X86_64.loadImm_cases .rax (BitVec.ofNat 32 w) with h' | ⟨_, h'⟩ <;> rw [h, h'] <;> rfl

/-! ## Eight entries at a time -/

/-- Two runs in a group, after the seeds of its first `j` entries, with the same `r15`. -/
abbrev RG (p : Params) (D : Nat) (SL : List String) (e j : Nat) : State → State → Prop :=
  RR p D SL (fun σ s => GS p D SL σ e j s) fun x y => x.gpr .r15 = y.gpr .r15

theorem slot_tr {p : Params} {D e j : Nat} (hj8 : j < 8) (hc : slotChk p e j = true) :
    RelCT isa (RG p D SL e j) (.block (setSR p e j)) (RG p D SL e (j + 1)) :=
  stepRR (F := fun s s' => s'.gpr .r15 = s.gpr .r15) (fun σ s _ h => slot_ok hj8 hc h)
    (block_tr (rs := [.rbx]) (setB2_blockOk _ _ _ _) fun x y h r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (h.lrel fun _ _ h => h.ia8.ia.st).regs (.rbx, scrLen p) (by simp [sgR, sgW]))
    fun x y x' y' h fx fy _ => by rw [fx, fy, h.2]

theorem call8_tr {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {p : Params} {e : Nat} (hc : callChk p e = true) :
    RelCT isa (RG p D SL e 8) (rej8At P (pS (aBase p + e)) (r8P p))
      (RR p D SL (fun σ s => IA8 p D SL σ (e + 8) s) fun x y => x.gpr .r15 = y.gpr .r15) := by
  have hc' := hc
  simp only [callChk, Bool.and_eq_true] at hc'
  unfold rej8At
  refine RelCT.seq (R := RR p D SL (J8 p D SL e)
      fun x y => x.gpr .r15 = y.gpr .r15 ∧ (x.gpr .rax).setWidth 32 = (y.gpr .rax).setWidth 32) ?_ ?_
  · refine stepRR (F := fun s s' => s'.gpr .r15 = s.gpr .r15) (fun σ s _ h => callG_ok hP hc h)
      ((rej8Call_tr hP hc'.2).mono (fun x y h => ⟨h.lrel fun _ _ h => h.ia8.ia.st, ?_⟩) fun _ _ h => h)
      fun x y x' y' h fx fy q => ⟨by rw [fx, fy, h.2], q⟩
    obtain ⟨⟨σ₁, σ₂, _, _, hpub, g₁, g₂⟩, _⟩ := h
    exact g₁.seeds g₂ (pub_rho hpub)
  · refine stepRR (F := fun s s' => s'.gpr .r15 =
        BitVec.setWidth 64 ((s.gpr .r15).setWidth 32 &&& (s.gpr .rax).setWidth 32))
      (fun σ s _ h => WP.conj (and8_ok hc h) (WP.mono (and15_ok s) fun _ h => h.1))
      (block_nomem_tr (fun i hi s => by simp only [List.mem_singleton] at hi; subst hi; rfl))
      fun x y x' y' h fx fy _ => by rw [fx, fy, h.2.1, h.2.2]

theorem sample8_tr {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {p : Params} {e : Nat} (hc : g8Chk p e = true) :
    RelCT isa (RR p D SL (fun σ s => IA8 p D SL σ e s) fun x y => x.gpr .r15 = y.gpr .r15) (sample8 P p e)
      (RR p D SL (fun σ s => IA8 p D SL σ (e + 8) s) fun x y => x.gpr .r15 = y.gpr .r15) := by
  simp only [g8Chk, Bool.and_eq_true] at hc
  unfold sample8
  exact RelCT.seq (RelCT.mono (seqR_tr (f := fun j => .block (setSR p e j)) (R := RG p D SL e) 8 0
      fun j _ hj => slot_tr (by omega_using [hj]) (List.all_eq_true.mp hc.1 j (List.mem_range.mpr (by omega_using [hj]))))
    (fun x y h => RR.mono h (fun σ s h => ⟨h, fun _ h => absurd h (Nat.not_lt_zero _)⟩) id) fun _ _ h => h)
    (call8_tr hP hc.2)

/-! ## The matrix -/

theorem cpR8_tr {p : Params} {D j : Nat} (hj : j < 8) (hc : cpChk p j = true) (hsk : 32 ≤ p.skLen) :
    RelCT isa (RR p D SL (fun σ s => ICopy p D SL σ j s) fun _ _ => True) (cpR8 j)
      (RR p D SL (fun σ s => ICopy p D SL σ (j + 1) s) fun _ _ => True) :=
  stepRR (F := fun _ _ => True) (fun σ s _ h => WP.mono (cpR8_ok hc hsk h) fun _ h => ⟨h, trivial⟩)
    (copy_tr (by decide) (by decide) (show oRS8 + 34 * j < 2 ^ 31 by simp only [oRS8]; omega_using [hj]) (by decide) (by decide)
      fun x y h => ⟨(h.lrel fun _ _ h => h.st).regs (.rbx, scrLen p) (by simp [sgR, sgW]),
        (h.lrel fun _ _ h => h.st).regs (.r13, p.skLen) (by simp [sgR, sgW])⟩)
    fun _ _ _ _ _ _ _ _ => trivial

theorem expandA_tr {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {p : Params} (hc : aChk p = true) :
    RelCT isa (RR p D SL (fun σ s => St p D SL σ s ∧ s.gpr .r15 = 1) fun _ _ => True)
      (Impl.MlDsa.X86_64.Sign.expandA P p) (RA p D SL (p.k * p.ℓ)) := by
  simp only [aChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hsk, hc8⟩, hg⟩, ht⟩ := hc
  have h8 := g8Chk_le ht
  unfold Impl.MlDsa.X86_64.Sign.expandA
  have hC := seqR_tr (f := cpR8) (R := fun j => RR p D SL (fun σ s => ICopy p D SL σ j s) fun _ _ => True) 8 0
    fun j _ hj => cpR8_tr (by omega_using [hj]) (hc8 j (by omega_using [hj])) hsk
  refine RelCT.seq (R := RR p D SL (fun σ s => ICopy p D SL σ 8 s) fun _ _ => True)
    (RelCT.mono hC (fun x y h => RR.mono h (fun σ s h => ⟨h.1, fun _ h => absurd h (Nat.not_lt_zero _), h.2⟩) id)
      fun _ _ h => h) ?_
  have hG := seqR_tr (f := fun g => sample8 P p (8 * g))
    (R := fun g => RR p D SL (fun σ s => IA8 p D SL σ (8 * g) s) fun x y => x.gpr .r15 = y.gpr .r15) (p.k * p.ℓ / 8) 0
    fun g _ hg' => sample8_tr hP (hg g (by omega_using [hg']))
  rw [Nat.zero_add] at hG
  refine RelCT.seq (RelCT.mono hG (fun x y h => ?_) fun _ _ h => h) ?_
  · obtain ⟨⟨σ₁, σ₂, p₁, p₂, hpub, i₁, i₂⟩, _⟩ := h
    exact ⟨⟨σ₁, σ₂, p₁, p₂, hpub, i₁.ia8, i₂.ia8⟩, i₁.r15.trans i₂.r15.symm⟩
  generalize hn : (p.k * p.ℓ % 8 + 7) / 8 = n
  obtain ⟨t1, t2, t3⟩ := tail_eq hn h8
  have hT := seqR_tr (f := fun _ => sample8 P p (p.k * p.ℓ - 8))
    (R := fun k => RR p D SL (fun σ s => IA8 p D SL σ (p.k * p.ℓ - 8 * n + 8 * k) s) fun x y => x.gpr .r15 = y.gpr .r15) n 0
    fun k _ hk => by
      obtain ⟨e1, e2⟩ := t3 k (by omega_using [hk])
      rw [e1, e2]; exact sample8_tr hP ht
  rw [Nat.zero_add, t2] at hT
  exact RelCT.mono hT (fun x y h => RR.mono h (fun σ s h => h.le t1) id) fun x y h => RR.mono h (fun σ s h => h.ia) id

/-- Two runs agree on the flag: whether they copy `Â` from the key's rows or sample it. -/
theorem matrix_tr {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {p : Params} (hc : aChk p = true) (hm : mxChk p = true)
    (hk : pkChk p = true) :
    RelCT isa (RR p D SL (fun σ s => St p D SL σ s ∧ s.gpr .r15 = 1) fun _ _ => True)
      (Impl.MlDsa.X86_64.Sign.matrix P p) (RA p D SL (p.k * p.ℓ)) := by
  obtain ⟨hin, -⟩ := pkChk_spec hk
  unfold Impl.MlDsa.X86_64.Sign.matrix
  refine RelCT.seq (R := RR p D SL (fun σ s => (St p D SL σ s ∧ s.gpr .r15 = 1) ∧ s.zf = some (σ.gpr .r9 == 0)) fun _ _ => True)
    (stepRR (F := fun _ _ => True) (fun σ s _ h => WP.mono (testFlag_ok (D := D) h.1.top (h.1.lay.iR hin))
        fun s1 ⟨hP1, hcs, _, hz⟩ => ⟨⟨⟨h.1.step hP1 (mxChk_spec hm).2, (hcs _ (by decide)).trans h.2⟩, hz⟩, trivial⟩)
      (block_tr (rs := [.rbx]) rfl fun x y h r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact (h.lrel fun _ _ h => h.1).regs (.rbx, scrLen p) (by simp [sgR, sgW]))
      fun _ _ _ _ _ _ _ _ => trivial) ?_
  refine RelCT.ite (fun x y h => ?_) ?_ ?_
  · obtain ⟨⟨σ₁, σ₂, _, _, hpub, ⟨_, z₁⟩, ⟨_, z₂⟩⟩, _⟩ := h
    show x.zf.map (!·) = y.zf.map (!·)
    rw [z₁, z₂, hpub.1.2.2.2.2.2.2.2]
  · refine RelCT.mono (seqR_tr (R := fun r => RR p D SL (fun σ s => IRow p D SL r σ s ∧ σ.gpr .r9 ≠ 0) fun _ _ => True) p.k 0
        fun r _ hr => ?_) (fun x y ⟨⟨⟨σ₁, σ₂, p₁, p₂, hpub, ⟨i₁, z₁⟩, ⟨i₂, z₂⟩⟩, _⟩, hb⟩ => ?_) fun x y h => ?_
    · have hr' : r < p.k := by omega_using [hr]
      obtain ⟨-, -, -, h0, hn, hd, hs, hsr⟩ := copyChk_spec ((mxChk_spec hm).1 r hr').1
      exact stepRR (F := fun _ _ => True)
        (fun σ s hpre h => WP.mono (copyRow_ok hpre h.2 hP.hD' hm hk hr' h.1) fun _ h' => ⟨⟨h', h.2⟩, trivial⟩)
        (copy_tr h0 hn hd hs hsr fun x y h =>
          ⟨(h.lrel fun _ _ h => h.1.1.st).regs (.rbx, scrLen p) (by simp [sgR, sgW]),
            (h.lrel fun _ _ h => h.1.1.st).regs (.r13, p.skLen) (by simp [sgR, sgW])⟩)
        fun _ _ _ _ _ _ _ _ => trivial
    · have hb' : x.zf.map (!·) = some true := hb
      rw [z₁] at hb'
      have f₁ : σ₁.gpr .r9 ≠ 0 := by simpa using hb'
      have start : ∀ {σ s}, St p D SL σ s ∧ s.gpr .r15 = 1 → IRow p D SL 0 σ s := fun h =>
        ⟨⟨h.1, .inr h.2, fun _ => ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩,
          fun h0 => absurd (h0.symm.trans h.2) (by decide)⟩, h.2⟩
      exact ⟨⟨σ₁, σ₂, p₁, p₂, hpub, ⟨start i₁, f₁⟩, ⟨start i₂, hpub.1.2.2.2.2.2.2.2 ▸ f₁⟩⟩, trivial⟩
    · rw [Nat.zero_add] at h
      obtain ⟨⟨σ₁, σ₂, p₁, p₂, hpub, ⟨i₁, _⟩, ⟨i₂, _⟩⟩, _⟩ := h
      rw [Nat.mul_comm p.k]
      exact ⟨⟨σ₁, σ₂, p₁, p₂, hpub, i₁.1, i₂.1⟩, i₁.2.trans i₂.2.symm⟩
  · exact RelCT.mono (expandA_tr hP hc) (fun x y ⟨h, _⟩ => RR.mono h (fun _ _ h => h.1) id) fun _ _ h => h

end VG.Proof.MlDsa.X86_64.Sign

end

end

/-!
# ML-DSA signing on x86-64: constant time

Two runs whose entry states agree on `signK`'s public data (`signLeak` among
them) leak the same: the prologue and the return only the pointers, `ExpandA`
only `ρ` (`matrix_tr`), and the rest what `signLeak` says after `ρ`, on
which they agree once `ExpandA` finished (`pub_leq`, `rest_tr`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Sign

variable {SL : List String}

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Sign
open VG.Proof.MlKem.X86_64 (Rel2 relStart)
open VG.Proof.MlDsa.Sign
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

section
variable {p : Params} {D : Nat} {SL : List String}

/-- Two runs whose `ExpandA` finished agree on what their loops leak. -/
theorem pub_leq {σ₁ σ₂ : State} (hpub : (signKS p D SL).pub σ₁ σ₂)
    (hA₁ : expandA p maxBounds (rhoOf p σ₁) = some (amat p (Am p σ₁)))
    (hA₂ : expandA p maxBounds (rhoOf p σ₂) = some (amat p (Am p σ₂))) : LeakEq p 0 σ₁ σ₂ := by
  have e := hpub.1.2.2.2.2.2.2.1
  rw [signLeak_eq hA₁, signLeak_eq hA₂] at e
  have hρ : (skOf p σ₁).take 32 = (skOf p σ₂).take 32 := pub_rho hpub
  rw [hρ] at e
  exact List.append_cancel_left e

theorem rr_rs {I E : State → State → Prop} {x y : State} (h : RR p D SL I E x y) : RS p D SL (fun _ _ => True) I x y := by
  obtain ⟨⟨σ₁, σ₂, p₁, p₂, hpub, i₁, i₂⟩, _⟩ := h
  exact ⟨σ₁, σ₂, p₁, p₂, hpub, trivial, i₁, i₂⟩

theorem sign_ct {P : Prims} (hP : PrimsOk P D SL) (h3 : Ok3 p) (hdot : DotSl P p SL) :
    ConstantTime isa (signKS p D SL).pre (signKS p D SL).pub (Impl.MlDsa.X86_64.Sign.sign P p) := by
  have hc := allChk_ok h3
  simp only [allChk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨ha, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hf⟩ := hc
  have hf' := hf
  simp only [fChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hf'
  obtain ⟨⟨⟨⟨⟨⟨⟨st0, fa0⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hsz⟩ := hf'
  refine relStart (Q := fun _ _ => True) ?_
  unfold Impl.MlDsa.X86_64.Sign.sign
  refine RelCT.seq (RelCT.mono (relInvE (J := fun σ s => Top σ s ∧ Frame [⟨σ.gpr .r8, scrLen p⟩] σ.mem s.mem ∧
      s.gpr .r15 = 1 ∧ s.gpr .rdx = σ.gpr .rdx ∧ s.syms = σ.syms) (E := fun _ _ => True)
    (fun σ s hp hs => by
      subst hs
      exact WP.mono_syms (pro_ok hp hsz.1) fun s₁ ⟨h₁, _, hf₁, h15, hdx⟩ hy => ⟨h₁, hf₁, h15, hdx, hy⟩)
    (block_tr (rs := [.r8]) rfl fun x y ⟨⟨σ₁, σ₂, _, _, hpub, h₁, h₂⟩, _⟩ r hr => by
      simp only [List.mem_singleton] at hr; subst hr h₁ h₂
      exact hpub.1.2.2.2.2.1)) (fun x y h => ⟨h, trivial⟩) fun _ _ h => h) ?_
  refine RelCT.seq (relInvE (J := fun σ s => St p D SL σ s ∧ s.gpr .r15 = 1)
    (fun σ s hp ⟨h₁, hf₁, h15, hdx, hy⟩ => WP.mono (rndCopy_ok hP h3 hp h₁ hf₁ hdx hy)
      fun _ ⟨a, b, c, d, e⟩ => ⟨entry_st hP h3 hp a b c d, e.trans h15⟩)
    (copy_tr (dst := sc oRND) (src := (.rdx, 0)) ⟨by decide, by decide⟩ (by decide) (by decide) (by decide)
      (by decide) fun x y ⟨⟨σ₁, σ₂, _, _, hpub, i₁, i₂⟩, _⟩ =>
        ⟨by rw [i₁.1.regs (.rbx, .r8) (by decide), i₂.1.regs (.rbx, .r8) (by decide), hpub.1.2.2.2.2.1],
          by rw [i₁.2.2.2.1, i₂.2.2.2.1, hpub.1.2.2.1]⟩)) ?_
  refine RelCT.seq (matrix_tr hP ha (mxChk_ok h3) (pkChk_ok h3)) ?_
  refine RelCT.seq (Q := fun _ _ => True) (R := fun (x y : State) => ∀ r ∈ [Reg.rbx], x.gpr r = y.gpr r) ?_
    (VG.Proof.MlKem.X86_64.taintRel [.rbx] (fun x y h => h) (by taint_decide))
  unfold ifOk
  refine ifOkElse_tr (D := D) (P := RA p D SL (p.k * p.ℓ)) (fun x y h => by rw [h.2]) (RelCT.mono (rest_tr hP h3 hdot)
    (fun x y ⟨x₀, y₀, ⟨⟨σ₁, σ₂, p₁, p₂, hpub, i₁, i₂⟩, h15⟩, ⟨hPx, _, _⟩, ⟨hPy, _, _⟩, hne⟩ => ?_)
    fun x y h => lrel_rbx (h.lrel fun _ _ h => h.st))
    (RelCT.mono nil_tr (fun _ _ h => h) fun x y h =>
      ifOk_rbx (I := fun σ s => IA p D SL σ (p.k * p.ℓ) s) (fun _ _ h => h.st) (E := fun _ _ => True)
        (C := fun x₀ => (x₀.gpr .r15).setWidth 32 = 0)
        (by obtain ⟨x₀, y₀, R, hx, hy, h0⟩ := h; exact ⟨x₀, y₀, rr_rs R, hx, hy, h0⟩))
  have e₁ := r15_one i₁.r01 hne
  have e₂ : y₀.gpr .r15 = 1 := h15 ▸ e₁
  obtain ⟨ok₁, fam₁⟩ := i₁.ok e₁
  obtain ⟨ok₂, fam₂⟩ := i₂.ok e₂
  exact ⟨σ₁, σ₂, p₁, p₂, hpub, pub_leq hpub (expandA_max ok₁) (expandA_max ok₂),
    ⟨i₁.st.step hPx st0, ok₁, Fam.keep i₁.st.lay hPx fa0 fam₁⟩,
    ⟨i₂.st.step hPy st0, ok₂, Fam.keep i₂.st.lay hPy fa0 fam₂⟩⟩

end

end VG.Proof.MlDsa.X86_64.Sign

end

/-!
# ML-DSA signing on x86-64: verified

`vg_mldsa{44,65,87}_sign` (`sign (primsWith v.code) p`, for an implementation
`v` of the polynomial arithmetic) is verified against `signContract`, whose
`signLeak` says of each rejected iteration which check rejected it, and at
which polynomial: the checks of `z` and `r₀` stop at the first polynomial
that fails.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Sign

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Sign
open VG.Proof.MlDsa.Sign
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlDsa.X86_64 (Comp Same Same.ok ArithImpl Code.allInstrs_of_all)
open VG.Impl.MlDsa.X86_64.Arith (Backend)

/-! ## For any implementation of the polynomial arithmetic

A check that composes over the code (`Comp`) gives the same result on
signing with the polynomial arithmetic `B` as with every function of it
empty, if it holds of `B`'s functions (`sign_same`), so MXCSR (`sign_ctl`)
and the stack pointer (`sign_spSafe`) are checked by evaluating signing
with no implementation of it. -/

theorem Ok3.eta {p : Params} (h : Ok3 p) : p.η = 2 ∨ p.η = 4 := by
  rcases h with rfl | rfl | rfl <;> decide

theorem sign_same {m mc : Prog isa → Bool} (hm : Comp m mc) {B : Backend} (h1 : mc B.nttFrom = true)
    (h2 : mc B.invNtt = true) (h7 : mc B.rej8 = true) (h8 : mc B.expandMask4 = true) (h9 : mc B.highPack = true)
    (h10 : mc B.lowBits = true) (h11 : mc B.normLt = true) (h12 : mc B.hintT0 = true)
    (h13 : mc B.dot4 = true) (h14 : mc B.dot5 = true) (h15 : mc B.dot7 = true)
    (h16 : mc B.addWin = true) (h18 : mc B.bitPack = true)
    (h19 : mc B.bitUnpack = true) (h20 : mc B.expandMask8 = true) {K : Impl.Sha3.X86_64.Stream.Callee}
    (h21 : mc (Impl.Sha3.X86_64.Stream.absorbWith K) = true) (h22 : mc (Impl.Sha3.X86_64.Stream.padWith K) = true)
    (h23 : mc (Impl.Sha3.X86_64.Stream.squeezeWith K) = true)
    (h25 : mc (Impl.MlDsa.X86_64.Sample.sampleInBall K) = true) (h28 : mc (Impl.MlDsa.X86_64.Sample.ballOfState K) = true) (p : Params)
    (h24 : ∀ ℓ c, B.ahead ℓ = some c → mc c = true) (h26 : mc (B.smallTable p.η) = true) (h27 : mc B.windows = true) :
    Same m (Impl.MlDsa.X86_64.Sign.sign (primsWith B true K) p) (Impl.MlDsa.X86_64.Sign.sign (primsE true) p) := by
  have hd : mc ((primsWith B true K).dot p.ℓ) = true := by
    unfold Prims.dot; split
    · exact h13
    · split
      · exact h14
      · exact h15
  have he : (primsE true).dot p.ℓ = .block [] := by
    unfold Prims.dot; split
    · rfl
    · split <;> rfl
  have ho : ∀ {n : String} (c : Prog isa), mc c = true → mc ((primsWith B true K).orAhead p.ℓ n c).2 = true := fun c hc => by
    unfold Prims.orAhead
    split
    · exact h24 _ _ (by assumption)
    · exact hc
  have hb : mc ((primsWith B true K).ballFn p.ℓ).2 = true := ballFn_cases B true K p.ℓ (m := fun _ c => mc c = true) h28 h25
  have hk : mc ((primsWith B true K).mask p.ℓ) = true := by
    unfold Prims.mask; split
    · exact h20
    · exact h8
  have hk' : ((primsE true).orAhead p.ℓ (maskName p.ℓ) ((primsE true).mask p.ℓ)).2 = .block [] := by
    show (primsE true).mask p.ℓ = _
    unfold Prims.mask; split <;> rfl
  have hi : ∀ {n n' : String} {c c' : Prog isa}, mc c = true → c' = .block [] →
      Same m (Code.icalls (.callr .r11) [(n, c)]) (Code.icalls (.callr .r11) [(n', c')]) :=
    fun hc he => he ▸ Same.icall hm hc _ _ _ _
  unfold Impl.MlDsa.X86_64.Sign.sign
  same_tac hm
  all_goals first
    | (refine hi ?_ rfl; assumption)
    | exact hi hd he
    | exact hi hb rfl
    | exact hi (ho _ h8) rfl
    | exact hi (ho _ h20) rfl
    | exact hi (ho _ hk) hk'

theorem sign0_ctlC {p : Params} (h3 : Ok3 p) :
    ctlC (Impl.MlDsa.X86_64.Sign.sign (primsE true) p) = true := by
  rcases h3 with rfl | rfl | rfl
  · exact (by lit_decide : ctlC sign44V = true)
  · exact (by lit_decide : ctlC sign65V = true)
  · exact (by lit_decide : ctlC sign87V = true)

theorem sign0_sp {p : Params} (h3 : Ok3 p) :
    (Impl.MlDsa.X86_64.Sign.sign (primsE true) p).allInstrs (fun i => !isa.writesSp i) = true := by
  rcases h3 with rfl | rfl | rfl
  · exact (by lit_decide : sign44V.allInstrs (fun i => !isa.writesSp i) = true)
  · exact (by lit_decide : sign65V.allInstrs (fun i => !isa.writesSp i) = true)
  · exact (by lit_decide : sign87V.allInstrs (fun i => !isa.writesSp i) = true)

variable (v : ArithImpl) (Q : Proof.Sha3.X86_64.Permutation) {p : Params} (h3 : Ok3 p)
include h3

theorem sign_ctl : ctlOk (Impl.MlDsa.X86_64.Sign.sign (primsWith v.code true Q.callee) p) = true :=
  ctlOk_of_ctlC (Same.ok (sign_same Comp.ctlC v.ok.nttFrom.ctl v.ok.invNtt.ctl v.ok.rej8.ctl v.ok.expandMask4.ctl v.ok.highPack.ctl v.ok.lowBits.ctl
    v.ok.normLt.ctl v.ok.hintT0.ctl (v.ok.dot 4 (.inl rfl)).ctl (v.ok.dot 5 (.inr (.inl rfl))).ctl
    (v.ok.dot 7 (.inr (.inr rfl))).ctl v.ok.addWin.ctl v.ok.bitPack.ctl v.ok.bitUnpack.ctl v.ok.expandMask8.ctl
    (ctlOk_of_noLoad (Proof.Sha3.X86_64.Instances.sponge_noMx Q).1)
    (ctlOk_of_noLoad (Proof.Sha3.X86_64.Instances.sponge_noMx Q).2.1)
    (ctlOk_of_noLoad (Proof.Sha3.X86_64.Instances.sponge_noMx Q).2.2) (Proof.MlDsa.X86_64.Sample.sampleInBall_ctl Q) (Proof.MlDsa.X86_64.Sample.ballOfState_ctl Q) p (fun ℓ _ h => (v.ok.ahead ℓ _ h).ctl) (v.ok.smallTable _ h3.eta).ctl v.ok.windows.ctl) (sign0_ctlC h3))

theorem sign_spSafe : (Impl.MlDsa.X86_64.Sign.sign (primsWith v.code true Q.callee) p).all (fun i => !isa.writesSp i) = true :=
  Code.all_of_allInstrs (Same.ok (sign_same (Comp.all _) (Code.allInstrs_of_all v.ok.nttFrom.sp)
    (Code.allInstrs_of_all v.ok.invNtt.sp) (Code.allInstrs_of_all v.ok.rej8.sp)
    (Code.allInstrs_of_all v.ok.expandMask4.sp)
    (Code.allInstrs_of_all v.ok.highPack.sp) (Code.allInstrs_of_all v.ok.lowBits.sp)
    (Code.allInstrs_of_all v.ok.normLt.sp) (Code.allInstrs_of_all v.ok.hintT0.sp)
    (Code.allInstrs_of_all (v.ok.dot 4 (.inl rfl)).sp) (Code.allInstrs_of_all (v.ok.dot 5 (.inr (.inl rfl))).sp)
    (Code.allInstrs_of_all (v.ok.dot 7 (.inr (.inr rfl))).sp)
    (Code.allInstrs_of_all v.ok.addWin.sp)
    (Code.allInstrs_of_all v.ok.bitPack.sp) (Code.allInstrs_of_all v.ok.bitUnpack.sp)
    (Code.allInstrs_of_all v.ok.expandMask8.sp)
    (Code.allInstrs_of_all (Proof.Sha3.X86_64.Instances.sponge_spSafe Q).1)
    (Code.allInstrs_of_all (Proof.Sha3.X86_64.Instances.sponge_spSafe Q).2.1)
    (Code.allInstrs_of_all (Proof.Sha3.X86_64.Instances.sponge_spSafe Q).2.2)
    (Proof.MlDsa.X86_64.Sample.sampleInBall_spSafe Q) (Proof.MlDsa.X86_64.Sample.ballOfState_spSafe Q) p (fun ℓ _ h => Code.allInstrs_of_all (v.ok.ahead ℓ _ h).sp) (Code.allInstrs_of_all (v.ok.smallTable _ h3.eta).sp) (Code.allInstrs_of_all v.ok.windows.sp)) (sign0_sp h3))

end VG.Proof.MlDsa.X86_64.Sign
