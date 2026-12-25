module

public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Lazy
public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Vec
public import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
import VerifiedGarbage.Proof.MlDsa.Sign.Mem
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.VLay
import VerifiedGarbage.Proof.MlKem.X86_64.SampleLoop
import VerifiedGarbage.Proof.MlKem.X86_64.Bytes
import VerifiedGarbage.Proof.MlKem.X86_64.VLay
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Mxcsr
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Ntt
public import VerifiedGarbage.Proof.Framework.X86_64.Call

/-!
# ML-DSA on x86-64: transforms from a source

`vg_mldsa_ntt` in place by a call of `vg_mldsa_ntt_from` (`inPlace_correct`),
and `vg_mldsa_ntt_from` by a copy (`copyLoop_ok`) and a call of `vg_mldsa_ntt`
(`fromCopy_correct`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Arith

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Arith
open VG.Proof.MlDsa.Arith
open VG.Proof.MlDsa (coeffAt)
open VG.Proof.MlKem.X86_64 (writesIn writesOnly_of Keep Keep.gpr WP.keep gprPreserved_of sx_ofNat off_add contains_offset' wp_countdown)
open VG.Spec.MlDsa (Poly)
open VG.Proof.MlDsa.Arith.Representation (Form)

/-! ## Copies -/

/-- `l` bytes from byte `off` of a range. -/
theorem inRegions_off {rs : List Region} {a : Addr} {n off l : Nat} (h : InRegions rs a n) (hl : off + l ≤ n)
    (hn : n < 2 ^ 64) : InRegions rs (a + BitVec.ofNat 64 off) l := by
  obtain ⟨r, hr, hc⟩ := h
  refine ⟨r, hr, ?_⟩
  simp only [Region.Contains] at hc ⊢
  rw [Offset.add_sub_comm, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := off) (by omega_using [hl, hn])]
  have := Nat.mod_le ((a - r.base).toNat + off) (2 ^ 64)
  omega_using [hl, hc]

/-- Register `i` of an iteration of a copy. -/
theorem copyPair_ok {i : Nat} (s : State) (h0 : InRegions (s.rd ++ s.wr) (s.gpr .rsi + BitVec.ofNat 64 (16 * i)) 16)
    (h1 : InRegions s.wr (s.gpr .rdi + BitVec.ofNat 64 (16 * i)) 16) :
    WP isa (.block [.movdquLoad .xmm0 (VG.Impl.MlKem.X86_64.at_ .rsi (16 * i)),
      .movdquStore (VG.Impl.MlKem.X86_64.at_ .rdi (16 * i)) .xmm0]) s fun s' =>
      s'.mem = s.mem.writeW (s.gpr .rdi + BitVec.ofNat 64 (16 * i)) (s.mem.readW (s.gpr .rsi + BitVec.ofNat 64 (16 * i)) 128) ∧
      Keep [] s s' := by
  refine WP.keep _ ?_ (by rfl)
  vrunm [h0, h1]

/-- The end of an iteration. -/
theorem copyEnd_ok {u : Nat} (hu : u ≤ 4) (s : State) :
    WP isa (.block [.alu .add .rdi (.imm (BitVec.ofNat 32 (16 * u))), .alu .add .rsi (.imm (BitVec.ofNat 32 (16 * u))),
      .alu .sub .rcx (.imm 1)]) s fun s' =>
      (s'.mem = s.mem ∧ s'.gpr .rdi = s.gpr .rdi + BitVec.ofNat 64 (16 * u) ∧
        s'.gpr .rsi = s.gpr .rsi + BitVec.ofNat 64 (16 * u) ∧ s'.gpr .rcx = s.gpr .rcx - 1 ∧ s'.zf = some (s.gpr .rcx - 1 == 0)) ∧
      Keep [.rdi, .rsi, .rcx] s s' := by
  refine WP.keep _ ?_ (by rfl)
  vrunm [sx_ofNat (show 16 * u < 2 ^ 31 by omega_using [hu])]

/-- Byte `j` of a write of 16 bytes at `p + 16k`, of a read at `q + 16k`. -/
theorem copy_byte (m m' : Mem) (p q : Addr) {k j : Nat} (hj : j < 2 ^ 62) (hk : 16 * k + 16 < 2 ^ 62) :
    (m.writeW (p + BitVec.ofNat 64 (16 * k)) (m'.readW (q + BitVec.ofNat 64 (16 * k)) 128)) (p + BitVec.ofNat 64 j) =
      if 16 * k ≤ j ∧ j < 16 * k + 16 then m' (q + BitVec.ofNat 64 j) else m (p + BitVec.ofNat 64 j) := by
  split
  · rename_i h
    have e := writeW_byte m (p + BitVec.ofNat 64 (16 * k)) (m'.readW (q + BitVec.ofNat 64 (16 * k)) 128)
      (k := j - 16 * k) (by omega_using [h]) (by decide)
    rw [off_add, Nat.add_sub_cancel' h.1, byte_readW _ _ (by omega_using [h]), off_add, Nat.add_sub_cancel' h.1] at e
    exact e
  · rename_i h
    refine writeW_byte_off _ _ _ _ ?_
    rw [Offset.sub_toNat' _ (by omega_using [hk]) (by omega_using [hj])]
    split <;> omega_arith

/-- The first `m` registers of iteration `k` of a copy of `n` bytes from `S` to `P`. -/
theorem copyPairs_ok {P S : Addr} {n k u : Nat} (hu : u ≤ 4) (hk : 16 * u * k + 16 * u ≤ n) (hn : n < 2 ^ 31) {s₀ s : State}
    (hrd : InRegions (s₀.rd ++ s₀.wr) S n) (hwr : InRegions s₀.wr P n) (hdj : Region.Disjoint ⟨S, n⟩ ⟨P, n⟩)
    (hdi : s.gpr .rdi = P + BitVec.ofNat 64 (16 * u * k)) (hsi : s.gpr .rsi = S + BitVec.ofNat 64 (16 * u * k))
    (kk : Keep [.rcx, .rsi, .rdi] s₀ s) (hf : Frame [⟨P, n⟩] s₀.mem s.mem)
    (hc : ∀ j < 16 * u * k, s.mem (P + BitVec.ofNat 64 j) = s₀.mem (S + BitVec.ofNat 64 j)) : ∀ m ≤ u,
    WP isa (.block ((List.range m).flatMap fun i => [.movdquLoad .xmm0 (VG.Impl.MlKem.X86_64.at_ .rsi (16 * i)),
      .movdquStore (VG.Impl.MlKem.X86_64.at_ .rdi (16 * i)) .xmm0])) s fun s' =>
      Frame [⟨P, n⟩] s₀.mem s'.mem ∧
        (∀ j < 16 * u * k + 16 * m, s'.mem (P + BitVec.ofNat 64 j) = s₀.mem (S + BitVec.ofNat 64 j)) ∧ Keep [] s s'
  | 0, _ => by
    simp only [List.range_zero, List.flatMap_nil]
    exact WP.block_nil ⟨hf, hc, Keep.refl _ _⟩
  | m + 1, hm => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, WP.block_append_iff]
    refine WP.mono (copyPairs_ok hu hk hn hrd hwr hdj hdi hsi kk hf hc m (by omega_using [hm])) fun s1 ⟨hf1, hc1, k1⟩ => ?_
    have hb : 16 * (u * k + m) + 16 ≤ n := by rw [Nat.mul_add, ← Nat.mul_assoc]; omega_using [hk, hm]
    have eb : 16 * u * k + 16 * m = 16 * (u * k + m) := by rw [Nat.mul_add, ← Nat.mul_assoc]
    have ed : s1.gpr .rdi + BitVec.ofNat 64 (16 * m) = P + BitVec.ofNat 64 (16 * (u * k + m)) := by
      rw [k1.gpr (by simp), hdi, off_add, eb]
    have es : s1.gpr .rsi + BitVec.ofNat 64 (16 * m) = S + BitVec.ofNat 64 (16 * (u * k + m)) := by
      rw [k1.gpr (by simp), hsi, off_add, eb]
    refine WP.mono (copyPair_ok s1
      (by rw [k1.2.1, k1.2.2, kk.2.1, kk.2.2, es]; exact inRegions_off hrd hb (by omega_using [hn]))
      (by rw [k1.2.2, kk.2.2, ed]; exact inRegions_off hwr hb (by omega_using [hn]))) fun s2 ⟨hm2, k2⟩ =>
        ⟨?_, fun j hj => ?_, k1.trans k2⟩
    · rw [hm2, ed]
      exact hf1.writeW (List.mem_singleton_self _) _ (contains_offset' hb (by omega_using [hn]))
    · rw [hm2, ed, es, copy_byte _ _ _ _ (by omega_using [hn, hb, hj, eb]) (by omega_using [hn, hb])]
      split
      · rename_i h
        exact hf1.bytes (R := ⟨S, n⟩) (by simpa using hdj) (show n ≤ 2 ^ 64 by omega_using [hn]) (show j < n by omega_using [hb, h])
      · rename_i h
        exact hc1 j (by omega_using [h, hj, eb])

/-- A copy of `n` bytes from `S` to `P`, `16 u` in each of `N` iterations. -/
theorem copyLoop_ok {P S : Addr} {n u N : Nat} (u0 : 0 < u) (u4 : u ≤ 4) (N0 : 0 < N) (eN : 16 * u * N = n) (hn : n < 2 ^ 31)
    {s : State} (hdi : s.gpr .rdi = P) (hsi : s.gpr .rsi = S) (hcx : s.gpr .rcx = BitVec.ofNat 64 N)
    (hrd : InRegions (s.rd ++ s.wr) S n) (hwr : InRegions s.wr P n) (hdj : Region.Disjoint ⟨S, n⟩ ⟨P, n⟩) :
    WP isa (.loop (.block (copyBody u)) .ne) s fun s' =>
      (∀ j < n, s'.mem (P + BitVec.ofNat 64 j) = s.mem (S + BitVec.ofNat 64 j)) ∧ Frame [⟨P, n⟩] s.mem s'.mem ∧
        Keep [.rcx, .rsi, .rdi] s s' := by
  obtain hN : N ≤ n := by
    rw [← eN]; exact Nat.le_mul_of_pos_left _ (by omega_using [u0])
  refine WP.mono (wp_countdown (cnt := .rcx) (N := N) (by omega_using [hn, hN]) N0 (fun k s' =>
      s'.gpr .rdi = P + BitVec.ofNat 64 (16 * u * k) ∧ s'.gpr .rsi = S + BitVec.ofNat 64 (16 * u * k) ∧
      Frame [⟨P, n⟩] s.mem s'.mem ∧
      (∀ j < 16 * u * k, s'.mem (P + BitVec.ofNat 64 j) = s.mem (S + BitVec.ofNat 64 j)) ∧
      Keep [.rcx, .rsi, .rdi] s s')
    (fun k hk s' ⟨hdi, hsi, hf, hc, kk⟩ _ => ?_) (fun _ h => h)
    ⟨by rw [hdi]; simp, by rw [hsi]; simp, Frame.refl _ _, fun j hj => absurd hj (Nat.not_lt_zero _), Keep.refl _ _⟩ hcx)
    fun s' ⟨_, _, hf, hc, kk⟩ => ⟨by rw [← eN]; exact hc, hf, kk⟩
  have e1 : 16 * u * (k + 1) = 16 * u * k + 16 * u := Nat.mul_succ _ _
  have hb : 16 * u * k + 16 * u ≤ n := by rw [← e1, ← eN]; exact Nat.mul_le_mul_left _ hk
  rw [copyBody, WP.block_append_iff]
  refine WP.mono (copyPairs_ok u4 hb hn hrd hwr hdj hdi hsi kk hf hc u (Nat.le_refl _)) fun s2 ⟨hf2, hc2, k2⟩ =>
    WP.mono (copyEnd_ok u4 s2) fun s3 ⟨⟨hm3, hdi3, hsi3, hcx3, hz3⟩, k3⟩ => ?_
  have g : ∀ r, s2.gpr r = s'.gpr r := fun r => k2.gpr (by simp)
  exact ⟨⟨by rw [hdi3, g, hdi, off_add, e1], by rw [hsi3, g, hsi, off_add, e1], by rw [hm3]; exact hf2,
    by rw [hm3, e1]; exact hc2, ((kk.trans k2).trans k3).mono (by decide)⟩, by rw [hcx3, g], by rw [hz3, g]⟩

/-! ## The contracts -/

/-- `transK`, with 8 bytes of stack. -/
def transK8 (F G : Form) (t : Poly → Poly) : Contract isa where
  pre s := (transK F G t).pre s ∧ (below (s.gpr .rsp) 8).Disjoint (pR (s.gpr .rdi)) ∧
    (below (s.gpr .rsp) 8).Disjoint (pR (s.gpr .rsi))
  post := (transK F G t).post
  pub := (transK F G t).pub

/-- What a transform of the polynomial at `rdx` to `rdi` that needs no scratch needs: the two may be the same. -/
def fromW (F G : Form) (t : Poly → Poly) : Contract isa where
  pre s := pR (s.gpr .rdi) ∈ s.wr ∧ pR (s.gpr .rdx) ∈ s.rd ++ s.wr ∧ (retR s).Disjoint (pR (s.gpr .rdi)) ∧
    F.Ok s.mem (s.gpr .rdx)
  post s s' := G.Is s'.mem (s.gpr .rdi) (t (F.val s.mem (s.gpr .rdx)))
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧ s₁.gpr .rsp = s₂.gpr .rsp

/-- `vg_mldsa_ntt_from(out = rdi, scratch = rsi, src = rdx)`, with 8 bytes of stack. -/
def fromK (F G : Form) (t : Poly → Poly) : Contract isa where
  pre s :=
    s.rd = [pR (s.gpr .rdx)] ∧ s.wr = [pR (s.gpr .rdi), pR (s.gpr .rsi)] ∧ (pR (s.gpr .rdi)).Disjoint (pR (s.gpr .rsi)) ∧
    (pR (s.gpr .rdi)).Disjoint (pR (s.gpr .rdx)) ∧ (pR (s.gpr .rsi)).Disjoint (pR (s.gpr .rdx)) ∧
    ((retR s).Disjoint (pR (s.gpr .rdi)) ∧ (retR s).Disjoint (pR (s.gpr .rsi)) ∧ (retR s).Disjoint (pR (s.gpr .rdx))) ∧
    ((below (s.gpr .rsp) 8).Disjoint (pR (s.gpr .rdi)) ∧ (below (s.gpr .rsp) 8).Disjoint (pR (s.gpr .rsi)) ∧
      (below (s.gpr .rsp) 8).Disjoint (pR (s.gpr .rdx))) ∧ F.Ok s.mem (s.gpr .rdx)
  post s s' := G.Is s'.mem (s.gpr .rdi) (t (F.val s.mem (s.gpr .rdx)))
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧ s₁.gpr .rsp = s₂.gpr .rsp

/-- States that satisfy the preconditions. -/
def fromSat : State := { inPlaceSat with
  gpr := fun r => match r with
    | .rdi => 0x1000 | .rsi => 0x2000 | .rdx => 0x3000 | .rsp => 0x8000 | _ => 0
  rd := [⟨0x3000, 1024⟩] }

theorem trans8_agree {F G : Form} {t : Poly → Poly} (s₁ s₂ : State) (h₁ : (transK8 F G t).pre s₁) (h₂ : (transK8 F G t).pre s₂)
    (hp : (transK8 F G t).pub s₁ s₂) : X86_64.Taint.Agree (X86_64.Taint.ofRegs [.rdi, .rsi, .rsp]) s₁ s₂ :=
  trans_agree s₁ s₂ h₁.1 h₂.1 hp

theorem from_agree {F G : Form} {t : Poly → Poly} (s₁ s₂ : State) (_ : (fromK F G t).pre s₁) (_ : (fromK F G t).pre s₂)
    (hp : (fromK F G t).pub s₁ s₂) : X86_64.Taint.Agree (X86_64.Taint.ofRegs [.rdi, .rsi, .rdx, .rsp]) s₁ s₂ :=
  X86_64.Taint.agree_ofRegs fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    exacts [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]

theorem fromW_of {F G : Form} {t : Poly → Poly} {s : State} (h : (fromK F G t).pre s) : (fromW F G t).pre s := by
  obtain ⟨h1, h2, _, _, _, h3, _, h4⟩ := h
  exact ⟨by rw [h2]; simp, by rw [h1]; simp, h3.1, h4⟩

theorem ntt8_implies {mont : Bool} : Contract.Implies (transK8 .canonical (Representation.hat mont) Spec.MlDsa.ntt)
    (Representation.nttContract mont X86_64.abi 8) := by
  mldsa_implies [Representation.nttContract, Representation.transformContract, Proof.MlDsa.inPlaceSig, transK8, transK, below,
      X86_64.abi, X86_64.argRegs] [inPlaceSat] using inPlaceSat

theorem from_implies {mont : Bool} : Contract.Implies (fromK .canonical (Representation.hat mont) Spec.MlDsa.ntt)
    (Representation.nttFromContract mont X86_64.abi 8) := by
  mldsa_implies [Representation.nttFromContract, Representation.nttFromSig, fromK, below,
      X86_64.abi, X86_64.argRegs] [fromSat, inPlaceSat] using fromSat

theorem verified8 {mont : Bool} {c : Prog isa}
    (hc : ∀ s, (transK .canonical (Representation.hat mont) Spec.MlDsa.ntt).pre s → ∃ tr s', Exec isa c s tr s' ∧ abiPreserved s s' ∧
      (transK .canonical (Representation.hat mont) Spec.MlDsa.ntt).post s s')
    (hct : ConstantTime isa (transK .canonical (Representation.hat mont) Spec.MlDsa.ntt).pre
      (transK .canonical (Representation.hat mont) Spec.MlDsa.ntt).pub c) :
    Verified X86_64.target c (Representation.nttContract mont X86_64.abi 8) :=
  have h1 : ∀ s, (transK8 .canonical (Representation.hat mont) Spec.MlDsa.ntt).pre s → ∃ tr s', Exec isa c s tr s' ∧ abiPreserved s s' ∧
      (transK8 .canonical (Representation.hat mont) Spec.MlDsa.ntt).post s s' := fun s h => hc s h.1
  have h2 : ConstantTime isa (transK8 .canonical (Representation.hat mont) Spec.MlDsa.ntt).pre
      (transK8 .canonical (Representation.hat mont) Spec.MlDsa.ntt).pub c :=
    fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ => hct s₁ s₂ t₁ t₂ s₁' s₂' h₁.1 h₂.1
  Verified.of_correct h1 h2 ntt8_implies

/-! ## The functions -/

/-- The return address is not in the 8 bytes below it. -/
theorem ret_below8 (sp : Addr) : Region.Disjoint ⟨sp, 8⟩ (below sp 8) := by
  intro a h₁ h₂
  simp only [Region.Contains] at h₁ h₂
  bv_omega

/-- What a call stores its return address over. -/
theorem retR_callEntry (s : State) : retR s.callEntry = below (s.gpr .rsp) 8 := by
  rw [retR, State.callEntry_rsp]; rfl

section
variable {F G : Form} {t : Poly → Poly} {c : Prog isa} {name : String}

/-- A form of a polynomial away from the stack, after a call. -/
theorem is_callEntry {s : State} {p : Addr} (hd : (below (s.gpr .rsp) 8).Disjoint (pR p)) (h : F.Ok s.mem p) :
    F.Is s.callEntry.mem p (F.val s.mem p) :=
  Form.Is.frame (rs := [below (s.gpr .rsp) 8]) (by
      rw [State.callEntry_mem]
      exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (below_call _ (by decide) (by decide)))
    (fun r hr => by rw [List.mem_singleton.mp hr]; exact hd.symm) ⟨h, rfl⟩

theorem inPlace_correct (hc : ∀ s, (fromW F G t).pre s → ∃ tr s', Exec isa c s tr s' ∧ abiPreserved s s' ∧ (fromW F G t).post s s')
    (hsp : NoSp c) (h0 : c.depth = 0) (hctl : ctlOk (inPlace name c) = true)
    (hk : Code.allInstrs (writesIn [.rax, .rcx, .rdx, .r8, .r9, .r11]) (inPlace name c) = true) (s : State)
    (hs : (transK8 F G t).pre s) :
    ∃ tr s', Exec isa (inPlace name c) s tr s' ∧ abiPreserved s s' ∧ (transK8 F G t).post s s' := by
  obtain ⟨⟨_, hwr, _, hr, _, hF⟩, hb, _⟩ := hs
  have hW : WP isa (inPlace name c) s fun s' => G.Is s'.mem (s.gpr .rdi) (t (F.val s.mem (s.gpr .rdi))) ∧
      Frame [pR (s.gpr .rdi), below (s.gpr .rsp) 8] s.mem s'.mem := by
    refine WP.seq (WP.mono (Q := fun (s1 : State) => Keep [.rdx] s s1 ∧ s1.gpr .rdx = s.gpr .rdi ∧ s1.mem = s.mem)
      (WP.block_cons_iff.mpr ⟨s.setReg .rdx (s.gpr .rdi), rfl, WP.block_nil ⟨⟨fun r hr => by
        simp only [List.mem_singleton] at hr; simp only [RegUpd.gpr_setReg, hr, ite_false], rfl, rfl⟩,
        by rw [RegUpd.gpr_setReg, ite_eq_left rfl], rfl⟩⟩) fun s1 ⟨k1, d1, m1⟩ => ?_)
    have g1 : s1.gpr .rdi = s.gpr .rdi := k1.gpr (by decide)
    have p1 : s1.gpr .rsp = s.gpr .rsp := k1.gpr (by decide)
    have e1 : ∀ r, r ≠ .rsp → (s1.callEntry.withRegions [] [pR (s.gpr .rdi)]).gpr r = s1.gpr r := fun r h => by
      rw [State.withRegions_gpr, State.callEntry_gpr _ h]
    have hI := is_callEntry (F := F) (s := s1) (p := s.gpr .rdi) (by rw [p1]; exact hb) (by rw [m1]; exact hF)
    rw [m1] at hI
    refine WP.call (k := fromW F G t) (rd := []) (wr := [pR (s.gpr .rdi)]) hc hsp (by rw [h0]; decide) ?_ ?_ ?_
      fun s2 _ _ _ hf _ ⟨s3, m3, _, hp⟩ => ?_
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [e1 _ (by decide), g1]; exact List.mem_singleton_self _
      · rw [e1 _ (by decide), d1]; exact List.mem_singleton_self _
      · rw [e1 _ (by decide), g1]
        show (retR s1.callEntry).Disjoint _
        rw [retR_callEntry, p1]; exact hb
      · rw [e1 _ (by decide), d1]; exact hI.1
    · exact Covers.of_mem fun r hr => by rw [k1.2.2, hwr]; simp_all
    · exact Covers.of_mem fun r hr => by rw [k1.2.2, hwr]; simp_all
    · rw [h0, p1, m1] at hf
      refine ⟨?_, hf⟩
      have hp' : G.Is s3.mem ((s1.callEntry.withRegions [] [pR (s.gpr .rdi)]).gpr .rdi) (t (F.val s1.callEntry.mem
        ((s1.callEntry.withRegions [] [pR (s.gpr .rdi)]).gpr .rdx))) := hp
      rw [e1 _ (by decide), e1 _ (by decide), g1, d1, m3, hI.2] at hp'
      exact hp'
  obtain ⟨tr, s', he, ⟨hP, hf⟩, hkp⟩ := WP.keep [.rax, .rcx, .rdx, .r8, .r9, .r11] hW (writesOnly_of hk)
  exact ⟨tr, s', he, abiPreserved_of_ctl hctl he (gprPreserved_of hkp (by decide) hf (by
    simpa using ⟨hr, ret_below8 _⟩)), hP⟩

theorem fromCopy_correct (hc : ∀ s, (transK F G t).pre s → ∃ tr s', Exec isa c s tr s' ∧ abiPreserved s s' ∧ (transK F G t).post s s')
    (hsp : NoSp c) (h0 : c.depth = 0) (hctl : ctlOk (fromCopy name c) = true)
    (hk : Code.allInstrs (writesIn [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]) (fromCopy name c) = true) (s : State)
    (hs : (fromK F G t).pre s) :
    ∃ tr s', Exec isa (fromCopy name c) s tr s' ∧ abiPreserved s s' ∧ (fromK F G t).post s s' := by
  obtain ⟨hrd, hwr, d1, d2, _, ⟨r1, r2, _⟩, ⟨b1, b2, _⟩, hF⟩ := hs
  have hW : WP isa (fromCopy name c) s fun s' => G.Is s'.mem (s.gpr .rdi) (t (F.val s.mem (s.gpr .rdx))) ∧
      Frame [pR (s.gpr .rdi), pR (s.gpr .rsi), below (s.gpr .rsp) 8] s.mem s'.mem := by
    refine WP.seq (WP.mono (Q := fun (s1 : State) => Keep [.r8, .r9, .rsi, .rcx] s s1 ∧ (s1.gpr .r8 = s.gpr .rdi ∧ s1.gpr .r9 = s.gpr .rsi ∧
      s1.gpr .rsi = s.gpr .rdx ∧ s1.gpr .rcx = BitVec.ofNat 64 16) ∧ s1.mem = s.mem) (by
        refine WP.mono (WP.keep [.r8, .r9, .rsi, .rcx] (Q := fun (s1 : State) => (s1.gpr .r8 = s.gpr .rdi ∧ s1.gpr .r9 = s.gpr .rsi ∧
          s1.gpr .rsi = s.gpr .rdx ∧ s1.gpr .rcx = BitVec.ofNat 64 16) ∧ s1.mem = s.mem) (by vrund) (by rfl))
          fun _ ⟨a, b⟩ => ⟨b, a⟩) fun s1 ⟨k1, ⟨g8, g9, gs, gc⟩, m1⟩ => ?_)
    have g1 : s1.gpr .rdi = s.gpr .rdi := k1.gpr (by decide)
    refine WP.seq (WP.mono (copyLoop_ok (n := 1024) (by decide) (by decide) (by decide) (by decide) (by decide) g1 gs gc
      ⟨pR (s.gpr .rdx), by rw [k1.2.1, hrd]; simp, Region.contains_self _ _⟩
      ⟨pR (s.gpr .rdi), by rw [k1.2.2, hwr]; simp, Region.contains_self _ _⟩ d2.symm) fun s2 ⟨hc2, hf2, k2⟩ => ?_)
    rw [m1] at hc2 hf2
    refine WP.seq (WP.mono (Q := fun (s3 : State) => Keep [.rdi, .rsi] s2 s3 ∧ (s3.gpr .rdi = s2.gpr .r8 ∧ s3.gpr .rsi = s2.gpr .r9) ∧ s3.mem = s2.mem) (by
        refine WP.mono (WP.keep [.rdi, .rsi] (Q := fun (s3 : State) => (s3.gpr .rdi = s2.gpr .r8 ∧ s3.gpr .rsi = s2.gpr .r9) ∧ s3.mem = s2.mem)
          (by vrund) (by rfl)) fun _ ⟨a, b⟩ => ⟨b, a⟩) fun s3 ⟨k3, ⟨i1, i2⟩, m3⟩ => ?_)
    rw [k2.gpr (by decide), g8] at i1
    rw [k2.gpr (by decide), g9] at i2
    have p3 : s3.gpr .rsp = s.gpr .rsp := by rw [k3.gpr (by decide), k2.gpr (by decide), k1.gpr (by decide)]
    have w3 : s3.wr = [pR (s.gpr .rdi), pR (s.gpr .rsi)] := by rw [k3.2.2, k2.2.2, k1.2.2, hwr]
    have e1 : ∀ r, r ≠ .rsp → (s3.callEntry.withRegions [] [pR (s.gpr .rdi), pR (s.gpr .rsi)]).gpr r = s3.gpr r := fun r h => by
      rw [State.withRegions_gpr, State.callEntry_gpr _ h]
    have hF3 : F.Is s3.mem (s.gpr .rdi) (F.val s.mem (s.gpr .rdx)) := by
      rw [m3]; exact Form.Is.congr (fun i hi => Sign.coeffAt_congr₂ hc2 hi) ⟨hF, rfl⟩
    have hI := is_callEntry (F := F) (s := s3) (p := s.gpr .rdi) (by rw [p3]; exact b1) hF3.1
    rw [hF3.2] at hI
    refine WP.call (k := transK F G t) (rd := []) (wr := [pR (s.gpr .rdi), pR (s.gpr .rsi)]) hc hsp (by rw [h0]; decide) ?_ ?_ ?_
      fun s4 _ _ _ hf _ ⟨s5, m5, _, hp⟩ => ?_
    · simp only [transK, e1 _ (show Reg.rdi ≠ .rsp by decide), e1 _ (show Reg.rsi ≠ .rsp by decide), i1, i2]
      refine ⟨rfl, rfl, d1, ?_, ?_, hI.1⟩
      · show (retR s3.callEntry).Disjoint _
        rw [retR_callEntry, p3]; exact b1
      · show (retR s3.callEntry).Disjoint _
        rw [retR_callEntry, p3]; exact b2
    · rw [w3]; exact Covers.of_mem fun r hr => List.mem_append_right _ hr
    · rw [w3]; exact Covers.of_mem fun r hr => hr
    · rw [h0, p3, m3] at hf
      refine ⟨?_, (hf2.mono fun r hr => ?_).trans hf⟩
      · have hp' : G.Is s5.mem ((s3.callEntry.withRegions [] [pR (s.gpr .rdi), pR (s.gpr .rsi)]).gpr .rdi) (t (F.val s3.callEntry.mem
          ((s3.callEntry.withRegions [] [pR (s.gpr .rdi), pR (s.gpr .rsi)]).gpr .rdi))) := hp
        rw [e1 _ (by decide), i1, m5, hI.2] at hp'
        exact hp'
      · rw [List.mem_singleton.mp hr]; exact List.mem_cons_self ..
  obtain ⟨tr, s', he, ⟨hP, hf⟩, hkp⟩ := WP.keep [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] hW (writesOnly_of hk)
  exact ⟨tr, s', he, abiPreserved_of_ctl hctl he (gprPreserved_of hkp (by decide) hf (by
    simpa using ⟨r1, r2, ret_below8 _⟩)), hP⟩

end

end VG.Proof.MlDsa.X86_64.Arith
